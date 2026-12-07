/-
# Discrete Cross-Polytope Tensor-Product Resolvents, Delannoy Saddle Duality, and Maximal Bounds

This module formalizes:
1. **1D Normalized Discrete Resolvent & `d`-Fold Tensor-Product Factorization:**
   Positivity, summability, unit normalization `∑' k : ℤ, gResolvent1D r k = 1`, exact 1D discrete
   resolvent equation `(I - τ Δ_ℤ) G_τ = δ_0` (`τ = r / (1 - r)²`), `d`-fold `ℓ₁^d` sphere-constant
   factorization `G_τ^{⊗d}(x) = ((1 - r) / (1 + r))^d r^{‖x‖₁}`, `∑' x, G_τ^{⊗d}(x) = 1`, and scalar
   Laplace-mixture identities.
2. **Delannoy Cross-Polytopes, `(d ↔ R)` Saddle Duality, & Volume Sandwich:**
   Exact Delannoy recurrence and symmetry `D(d, R) = D(R, d)`, algebraic saddle duality
   `(1 + r(d, R)) / (1 - r(d, R)) = 1 / r(R, d)` and `Lambda_res d R = Lambda_res R d`,
   trapezoidal secant and unit-cube Delannoy volume sandwich
   `(2⌊R⌋₊)^d / d! ≤ D(d, ⌊R⌋₊) ≤ (2R + d)^d / d!`, unconditional boundary saddle bounds
   `Lambda_res 1 R < e` and `Lambda_res d 1 < e`, and two-sided maximal sandwich.
3. **Dimension-Free `ℓ^p(ℤ^d)` Norm `≤ p'` & Discrete Cross-Polytope Weak-`(1, 1)` Bounds:**
   Coordinatewise Fubini lift of 1D `ℓ^p(ℤ)` bounds to `ℓ^p(ℤ^d)`, probability-mixture Hölder/Tonelli
   lift giving `‖G_*^{⊗d} f‖_{ℓ^p(ℤ^d)} ≤ p' ‖f‖_{ℓ^p(ℤ^d)}` across `1 < p ≤ ∞`, resulting
   cross-polytope `ℓ^p(ℤ^d)` estimates, unconditional small-scale `2^m` Delannoy bucket strong
   `(ℓ¹, ℓ¹)` bounds, and macroscopic unit-cube transference plus strict `d`-lacunarity.

## References
* D. Kosz, J. Niksiński, & B. Wróbel, `arXiv:2604.15844v1` (2026), `Theorem 1.4, eq. (1.5), p. 2`.
* V. Ciccone, M. Hormozi, J. Madrid, J. Niksiński, & B. Wróbel, `arXiv:2610.10247v1` (2026), `Theorem 2.1, p. 7`.
* E. M. Stein & J.-O. Strömberg, *Ark. Mat.* **21** (1983), 259–269 (`Theorem 1, p. 260`), and
  J. M. Aldaz, *J. Math. Anal. Appl.* **449**(2) (2017), 1741–1753 (`Theorems 5.1–5.2, pp. 1751–1752`).
-/
import DiscreteLatticeBounds.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

open Set MeasureTheory Real Filter Topology
open scoped ENNReal BigOperators

namespace DiscreteLatticeBounds

/-! ## 1. 1D Normalized Discrete Resolvent & `d`-Fold Tensor-Product Factorization -/

/-- Resolvent scale parameter `τ(r) = r / (1 - r)² > 0` associated to `r ∈ (0, 1)`. -/
noncomputable def tauOfR (r : ℝ) : ℝ :=
  r / (1 - r) ^ 2

/-- Inverse parameter `r(τ) = (√(1 + 4τ) - 1) / (√(1 + 4τ) + 1) ∈ (0, 1)` for `τ > 0`. -/
noncomputable def rOfTau (τ : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * τ) - 1) / (Real.sqrt (1 + 4 * τ) + 1)

theorem tauOfR_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < tauOfR r := by
  unfold tauOfR
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  positivity

theorem rOfTau_mem_Ioo {τ : ℝ} (hτ : 0 < τ) : rOfTau τ ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold rOfTau
  have hs1 : 1 < Real.sqrt (1 + 4 * τ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * τ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hden : 0 < Real.sqrt (1 + 4 * τ) + 1 := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

theorem tauOfR_rOfTau {τ : ℝ} (hτ : 0 < τ) : tauOfR (rOfTau τ) = τ := by
  unfold tauOfR rOfTau
  set s := Real.sqrt (1 + 4 * τ)
  have hs0 : 0 ≤ 1 + 4 * τ := by linarith
  have hsq : s ^ 2 = 1 + 4 * τ := Real.sq_sqrt hs0
  have hspos : 0 < s + 1 := by
    have : 0 ≤ s := Real.sqrt_nonneg _
    linarith
  have h1r : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by
    field_simp [hspos.ne']
    ring
  rw [h1r]
  field_simp [hspos.ne']
  linarith [hsq]

/-- Normalized 1D discrete resolvent kernel `G_τ(k) = ((1 - r) / (1 + r)) r^{|k|}` on `ℤ`. -/
noncomputable def gResolvent1D (r : ℝ) (k : ℤ) : ℝ :=
  ((1 - r) / (1 + r)) * r ^ k.natAbs

/-- `d`-fold tensor-product discrete resolvent kernel `G_τ^{⊗d}(x) = ∏_{j=1}^d G_τ(x_j)` on `ℤ^d`. -/
noncomputable def gResolventTensor (d : ℕ) (r : ℝ) (x : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, gResolvent1D r (x j)

theorem gResolvent1D_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    0 < gResolvent1D r k := by
  unfold gResolvent1D
  have h1 : 0 < 1 - r := sub_pos.mpr hr.2
  have h2 : 0 < 1 + r := by linarith [hr.1]
  have h3 : 0 < r ^ k.natAbs := pow_pos hr.1 _
  positivity

theorem gResolvent1D_nonneg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    0 ≤ gResolvent1D r k :=
  (gResolvent1D_pos hr k).le

/-- Explicit equivalence `ℕ ⊕ ℕ ≃ ℤ` splitting `ℤ` into `Int.ofNat` (`k ≥ 0`) and `Int.negSucc` (`k < 0`). -/
private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun k := match k with
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv k := by cases k <;> rfl

theorem hasSum_pow_natAbs {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℤ => r ^ k.natAbs) ((1 + r) / (1 - r)) := by
  rw [← natSumNatEquivInt.hasSum_iff]
  have h1 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr.1.le hr.2
  have h2 : HasSum (fun n : ℕ => r ^ (n + 1)) (r * (1 - r)⁻¹) := by
    simpa [pow_succ'] using h1.mul_left r
  have hsum : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    field_simp [hne]
  rw [← hsum]
  exact h1.sum h2

theorem hasSum_gResolvent1D {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (gResolvent1D r) 1 := by
  unfold gResolvent1D
  have h := (hasSum_pow_natAbs hr).mul_left ((1 - r) / (1 + r))
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have h2 : 1 + r ≠ 0 := by linarith [hr.1]
  have hval : ((1 - r) / (1 + r)) * ((1 + r) / (1 - r)) = 1 := by
    field_simp [h1, h2]
  simpa [hval] using h

theorem summable_gResolvent1D {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (gResolvent1D r) :=
  (hasSum_gResolvent1D hr).summable

theorem tsum_gResolvent1D {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' k : ℤ, gResolvent1D r k) = 1 :=
  (hasSum_gResolvent1D hr).tsum_eq

/-- Exact 1D discrete resolvent PDE `(I - τ Δ_ℤ) G_τ = δ_0` on `ℤ`,
where `τ = r / (1 - r)²` and `(Δ_ℤ g)(k) = g(k + 1) + g(k - 1) - 2 g(k)`. -/
theorem gResolvent1D_discrete_pde {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    gResolvent1D r k -
      (r / (1 - r) ^ 2) *
        (gResolvent1D r (k + 1) + gResolvent1D r (k - 1) - 2 * gResolvent1D r k) =
      if k = 0 then 1 else 0 := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have h2 : 1 + r ≠ 0 := by linarith [hr.1]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = Int.negSucc n := by
      cases k with
      | ofNat m =>
        exfalso
        exact (Int.not_lt.mpr (Int.natCast_nonneg m)) hk
      | negSucc n => exact ⟨n, rfl⟩
    have hknz : Int.negSucc n ≠ 0 := by omega
    have ha : (Int.negSucc n).natAbs = n + 1 := rfl
    have hb : (Int.negSucc n + 1).natAbs = n := by omega
    have hc : (Int.negSucc n - 1).natAbs = n + 2 := by omega
    simp only [hknz, ↓reduceIte, gResolvent1D, ha, hb, hc]
    field_simp [h1, h2]
    ring
  · simp only [↓reduceIte, gResolvent1D]
    norm_num
    field_simp [h1, h2]
    ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨k.natAbs - 1, by omega⟩
    have hknz : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have ha : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    have hb : (((n + 1 : ℕ) : ℤ) + 1).natAbs = n + 2 := by omega
    have hc : (((n + 1 : ℕ) : ℤ) - 1).natAbs = n := by omega
    simp only [hknz, ↓reduceIte, gResolvent1D, ha, hb, hc]
    field_simp [h1, h2]
    ring

/-- Exact `d`-fold tensor-product factorization:
`G_τ^{⊗d}(x) = ((1 - r) / (1 + r))^d r^{∑_j |x_j|}`. -/
theorem gResolventTensor_eq (d : ℕ) (r : ℝ) (x : Fin d → ℤ) :
    gResolventTensor d r x = ((1 - r) / (1 + r)) ^ d * r ^ (∑ j : Fin d, (x j).natAbs) := by
  unfold gResolventTensor gResolvent1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

theorem gResolventTensor_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) (x : Fin d → ℤ) :
    0 < gResolventTensor d r x := by
  unfold gResolventTensor
  exact Finset.prod_pos (fun j _ => gResolvent1D_pos hr (x j))

theorem gResolventTensor_nonneg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) (x : Fin d → ℤ) :
    0 ≤ gResolventTensor d r x :=
  (gResolventTensor_pos hr d x).le

/-- Splitting equivalence `(ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ)` via `Fin.cons`. -/
private def intProdFinEquiv (d : ℕ) : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := by simp

theorem hasSum_gResolventTensor (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (gResolventTensor d r) 1 := by
  induction d with
  | zero =>
    have hval : gResolventTensor 0 r = fun _ => 1 := by
      ext x
      simp [gResolventTensor]
    rw [hval]
    simp
  | succ d ih =>
    rw [← (intProdFinEquiv d).hasSum_iff]
    have hprod :
        (gResolventTensor (d + 1) r ∘ intProdFinEquiv d) =
          fun p : ℤ × (Fin d → ℤ) => gResolvent1D r p.1 * gResolventTensor d r p.2 := by
      ext ⟨k, y⟩
      simp [intProdFinEquiv, gResolventTensor, Fin.prod_univ_succ]
    rw [hprod]
    let g : ℤ × (Fin d → ℤ) → ℝ := fun p => gResolvent1D r p.1 * gResolventTensor d r p.2
    have hg_nn : ∀ p, 0 ≤ g p := fun p =>
      mul_nonneg (gResolvent1D_nonneg hr p.1) (gResolventTensor_nonneg hr d p.2)
    have henn : (∑' p : ℤ × (Fin d → ℤ), ENNReal.ofReal (g p)) = 1 := by
      have h1 : (∑' k : ℤ, ENNReal.ofReal (gResolvent1D r k)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (gResolvent1D_nonneg hr) (summable_gResolvent1D hr),
          tsum_gResolvent1D hr, ENNReal.ofReal_one]
      have h2 : (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (gResolventTensor_nonneg hr d) ih.summable,
          ih.tsum_eq, ENNReal.ofReal_one]
      have hmul :
          (fun p : ℤ × (Fin d → ℤ) => ENNReal.ofReal (g p)) =
            fun p : ℤ × (Fin d → ℤ) =>
              ENNReal.ofReal (gResolvent1D r p.1) * ENNReal.ofReal (gResolventTensor d r p.2) := by
        ext ⟨k, y⟩
        exact ENNReal.ofReal_mul (gResolvent1D_nonneg hr k)
      rw [hmul, tsum_prod (f := fun k y =>
        ENNReal.ofReal (gResolvent1D r k) * ENNReal.ofReal (gResolventTensor d r y))]
      simp_rw [ENNReal.tsum_mul_left, h2, mul_one, h1]
    have hne_top : (∑' p : ℤ × (Fin d → ℤ), ENNReal.ofReal (g p)) ≠ ⊤ := by
      rw [henn]
      exact ENNReal.one_ne_top
    have hsum : Summable g := by
      have hst := ENNReal.summable_toReal hne_top
      simpa [ENNReal.toReal_ofReal (hg_nn _)] using hst
    have htsum : (∑' p, g p) = 1 := by
      have h := ENNReal.ofReal_tsum_of_nonneg hg_nn hsum
      rw [henn] at h
      have htr := congrArg ENNReal.toReal h
      simpa [ENNReal.toReal_ofReal (tsum_nonneg hg_nn)] using htr
    exact htsum ▸ hsum.hasSum

theorem summable_gResolventTensor (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (gResolventTensor d r) :=
  (hasSum_gResolventTensor d hr).summable

theorem tsum_gResolventTensor (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' x : (Fin d → ℤ), gResolventTensor d r x) = 1 :=
  (hasSum_gResolventTensor d hr).tsum_eq

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  have h : (2 : ℝ) = 1 + 1 := by norm_num
  rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

/-- Unit normalization of the standard exponential density `e^{-u}` on `(0, ∞)`. -/
theorem integral_exp_neg_Ioi :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
  have h := integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := (1 : ℝ)) zero_lt_one zero_lt_one
  have hion : EqOn (fun u : ℝ => Real.exp (-u))
      (fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ (1 : ℝ))) (Set.Ioi 0) := by
    intro u _
    dsimp only
    rw [Real.rpow_one, neg_one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hion, h]
  have hdiv : (1 : ℝ) / 1 + 1 = 2 := by norm_num
  rw [hdiv, gamma_two_eq_one]
  norm_num

/-- Scalar Laplace-mixture identity: for `τ > 0` and `lam ≥ 0`,
`(1 + τ * lam)⁻¹ = ∫_{0}^∞ e^{-u} e^{-u τ lam} du`. -/
theorem laplace_mixture_symbol {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam) :
    (1 + τ * lam)⁻¹ = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-u * τ * lam) := by
  have ha : 0 < 1 + τ * lam := by positivity
  have h := integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := 1 + τ * lam) zero_lt_one ha
  have hion : EqOn (fun u : ℝ => Real.exp (-u) * Real.exp (-u * τ * lam))
      (fun u : ℝ => Real.exp (-(1 + τ * lam) * u ^ (1 : ℝ))) (Set.Ioi 0) := by
    intro u _
    dsimp only
    rw [Real.rpow_one, ← Real.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hion, h]
  have hdiv : (-1 : ℝ) / 1 = -1 := by norm_num
  have hdiv2 : (1 : ℝ) / 1 + 1 = 2 := by norm_num
  rw [hdiv, hdiv2, gamma_two_eq_one, mul_one, Real.rpow_neg ha.le, Real.rpow_one]

/-- Product-of-exponentials identity `∏_{j=1}^d e^{-u_j} = e^{-∑_{j=1}^d u_j}` underlying the
`d`-fold `Exp(1)^{⊗d}` Laplace mixture. -/
theorem prod_exp_neg (d : ℕ) (u : Fin d → ℝ) :
    (∏ j : Fin d, Real.exp (-u j)) = Real.exp (-∑ j : Fin d, u j) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-! ## 2. Delannoy Cross-Polytopes, `(d ↔ R)` Saddle Duality, Volume Sandwich, & Maximal Sandwich -/

/-- Discrete `ℓ₁^d` cross-polytope `B_1^d(R) ∩ ℤ^d = {x ∈ [-R, R]^d : ∑_j |x_j| ≤ R}`. -/
def crossPolytope (d R : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ))).filter
    (fun x => ∑ j : Fin d, (x j).natAbs ≤ R)

/-- Delannoy number `D(d, R) = |B_1^d(R) ∩ ℤ^d|`. -/
def delannoy (d R : ℕ) : ℕ :=
  (crossPolytope d R).card

@[simp]
theorem mem_crossPolytope_iff {d R : ℕ} {x : Fin d → ℤ} :
    x ∈ crossPolytope d R ↔ (∑ j : Fin d, (x j).natAbs) ≤ R := by
  simp only [crossPolytope, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  have hj : (x j).natAbs ≤ R :=
    le_trans (Finset.single_le_sum (f := fun i : Fin d => (x i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h
  omega

theorem zero_mem_crossPolytope (d R : ℕ) : (0 : Fin d → ℤ) ∈ crossPolytope d R := by
  simp

theorem crossPolytope_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    crossPolytope d R₁ ⊆ crossPolytope d R₂ := by
  intro x hx
  rw [mem_crossPolytope_iff] at hx ⊢
  exact le_trans hx h

theorem delannoy_pos (d R : ℕ) : 0 < delannoy d R :=
  Finset.card_pos.mpr ⟨0, zero_mem_crossPolytope d R⟩

theorem delannoy_mono_right (d : ℕ) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    delannoy d R₁ ≤ delannoy d R₂ :=
  Finset.card_le_card (crossPolytope_mono h)

@[simp]
theorem delannoy_zero_left (R : ℕ) : delannoy 0 R = 1 := by
  unfold delannoy
  have h : crossPolytope 0 R = Finset.univ := by
    ext x
    simp only [mem_crossPolytope_iff, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
      Finset.mem_univ]
  rw [h, Finset.card_univ]
  exact Fintype.card_unique

@[simp]
theorem delannoy_zero_right (d : ℕ) : delannoy d 0 = 1 := by
  unfold delannoy
  have h : crossPolytope d 0 = {0} := by
    ext x
    simp only [mem_crossPolytope_iff, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, Int.natAbs_eq_zero, Finset.mem_singleton]
    exact ⟨fun hx => funext hx, fun hx j => by simp [hx]⟩
  rw [h, Finset.card_singleton]

private lemma sum_Icc_natAbs {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℕ → α) :
    (∑ t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g t.natAbs) =
      g 0 + 2 • ∑ s ∈ Finset.range m, g (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc :
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ)
            (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have ha1 : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    have ha2 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, Finset.sum_range_succ,
      ha1, ha2, smul_add, two_smul]
    abel

/-- Slice identity decomposing `D(d + 1, m)` along the leading coordinate `x_0 ∈ [-m, m]`:
`D(d + 1, m) = D(d, m) + 2 ∑_{k=0}^{m-1} D(d, k)`. -/
theorem delannoy_succ_eq_sum (d m : ℕ) :
    delannoy (d + 1) m = delannoy d m + 2 * ∑ k ∈ Finset.range m, delannoy d k := by
  let S := (Finset.Icc (-(m : ℤ)) (m : ℤ)).sigma (fun t : ℤ => crossPolytope d (m - t.natAbs))
  have hinj : Function.Injective
      (fun p : (_ : ℤ) × (Fin d → ℤ) => Fin.cons (α := fun _ => ℤ) p.1 p.2) := by
    rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ h
    have ht : t₁ = t₂ := by
      have h0 := congr_fun h 0
      simpa only [Fin.cons_zero] using h0
    have hy : y₁ = y₂ := by
      ext j
      have hj := congr_fun h j.succ
      simpa only [Fin.cons_succ] using hj
    exact Sigma.ext ht (heq_of_eq hy)
  let emb : ((_ : ℤ) × (Fin d → ℤ)) ↪ (Fin (d + 1) → ℤ) :=
    ⟨fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2, hinj⟩
  have hmap : S.map emb = crossPolytope (d + 1) m := by
    ext x
    simp only [S, emb, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, mem_crossPolytope_iff]
    constructor
    · rintro ⟨⟨t, y⟩, ⟨⟨ht1, ht2⟩, hy⟩, rfl⟩
      dsimp only at ht1 ht2 hy ⊢
      change (∑ i : Fin (d + 1), (Fin.cons (α := fun _ => ℤ) t y i).natAbs) ≤ m
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have htm : t.natAbs ≤ m := by omega
      omega
    · intro hx
      refine ⟨⟨x 0, Fin.tail x⟩, ⟨⟨?_, ?_⟩, ?_⟩, Fin.cons_self_tail x⟩
      · dsimp only
        have h0 : (x 0).natAbs ≤ m := by
          rw [Fin.sum_univ_succ] at hx
          omega
        omega
      · dsimp only
        have h0 : (x 0).natAbs ≤ m := by
          rw [Fin.sum_univ_succ] at hx
          omega
        omega
      · dsimp only
        rw [Fin.sum_univ_succ] at hx
        simp only [Fin.tail]
        omega
  have hcard : delannoy (d + 1) m = S.card := by
    unfold delannoy
    rw [← hmap, Finset.card_map]
  rw [hcard, Finset.card_sigma]
  change (∑ t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), delannoy d (m - t.natAbs)) = _
  rw [sum_Icc_natAbs m (fun s => delannoy d (m - s)), Nat.sub_zero, two_smul, two_mul]
  have hrefl :
      (∑ s ∈ Finset.range m, delannoy d (m - (s + 1))) = ∑ k ∈ Finset.range m, delannoy d k := by
    have h1 := Finset.sum_range_reflect (fun k => delannoy d k) m
    rw [← h1]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    congr 1
    omega
  rw [hrefl]

/-- Symmetric 3-term Delannoy recurrence `D(d + 1, R + 1) = D(d, R + 1) + D(d + 1, R) + D(d, R)`. -/
theorem delannoy_succ_succ (d R : ℕ) :
    delannoy (d + 1) (R + 1) = delannoy d (R + 1) + delannoy (d + 1) R + delannoy d R := by
  rw [delannoy_succ_eq_sum d (R + 1), delannoy_succ_eq_sum d R, Finset.sum_range_succ]
  ring

/-- Exact Delannoy `(d ↔ R)` symmetry `D(d, R) = D(R, d)`. -/
theorem delannoy_symm (d R : ℕ) : delannoy d R = delannoy R d := by
  induction h : d + R using Nat.strong_induction_on generalizing d R with
  | _ n ih =>
    subst h
    cases d with
    | zero => simp
    | succ d =>
      cases R with
      | zero => simp
      | succ R =>
        rw [delannoy_succ_succ, delannoy_succ_succ]
        have h1 : delannoy d (R + 1) = delannoy (R + 1) d :=
          ih (d + (R + 1)) (by omega) d (R + 1) rfl
        have h2 : delannoy (d + 1) R = delannoy R (d + 1) :=
          ih ((d + 1) + R) (by omega) (d + 1) R rfl
        have h3 : delannoy d R = delannoy R d :=
          ih (d + R) (by omega) d R rfl
        omega

theorem delannoy_one_left (R : ℕ) : delannoy 1 R = 2 * R + 1 := by
  rw [delannoy_succ_eq_sum 0 R]
  simp only [delannoy_zero_left, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

theorem delannoy_one_right (d : ℕ) : delannoy d 1 = 2 * d + 1 := by
  rw [delannoy_symm, delannoy_one_left]

/-- Exact Delannoy saddle parameter `r(d, R) = (√(d² + R²) - d) / R`. -/
noncomputable def rSaddle (d R : ℕ) : ℝ :=
  (Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2) - (d : ℝ)) / (R : ℝ)

/-- Exact Delannoy domination ratio
`Λ_res(d, R) = D(d, R)⁻¹ ((1 + r(d, R)) / (1 - r(d, R)))^d r(d, R)^{-R}`. -/
noncomputable def Lambda_res (d R : ℕ) : ℝ :=
  (1 / (delannoy d R : ℝ)) * ((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d *
    (rSaddle d R) ^ (-(R : ℝ))

theorem rSaddle_eq_div_add {d R : ℕ} (hR : 1 ≤ R) :
    rSaddle d R = (R : ℝ) / (Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2) + (d : ℝ)) := by
  unfold rSaddle
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hsum_pos : 0 < (d : ℝ) ^ 2 + (R : ℝ) ^ 2 := by nlinarith
  set S := Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2)
  have hSsq : S ^ 2 = (d : ℝ) ^ 2 + (R : ℝ) ^ 2 := Real.sq_sqrt hsum_pos.le
  have hden : 0 < S + (d : ℝ) := by
    have : 0 < S := Real.sqrt_pos.mpr hsum_pos
    positivity
  rw [div_eq_div_iff hR0.ne' hden.ne']
  nlinarith [hSsq]

theorem rSaddle_mem_Ioo {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    rSaddle d R ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [rSaddle_eq_div_add hR]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set S := Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2)
  have hRS : (R : ℝ) ≤ S := by
    calc (R : ℝ) = Real.sqrt ((R : ℝ) ^ 2) := (Real.sqrt_sq hR0.le).symm
      _ ≤ S := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hden : 0 < S + (d : ℝ) := by linarith
  exact ⟨div_pos hR0 hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Exact algebraic `(d ↔ R)` saddle duality `(1 + r(d, R)) / (1 - r(d, R)) = 1 / r(R, d)`. -/
theorem rSaddle_duality {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    (1 + rSaddle d R) / (1 - rSaddle d R) = 1 / rSaddle R d := by
  have hr := rSaddle_mem_Ioo hd hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1r : 1 - rSaddle d R ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have hrd_inv : 1 / rSaddle R d = (Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2) + (R : ℝ)) / (d : ℝ) := by
    rw [rSaddle_eq_div_add hd, one_div_div, add_comm ((R : ℝ) ^ 2) ((d : ℝ) ^ 2)]
  rw [hrd_inv]
  set S := Real.sqrt ((d : ℝ) ^ 2 + (R : ℝ) ^ 2)
  have hSsq : S ^ 2 = (d : ℝ) ^ 2 + (R : ℝ) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [div_eq_div_iff h1r hd0.ne']
  unfold rSaddle
  field_simp [hR0.ne']
  nlinarith [hSsq]

/-- Saddle power-product symmetry under `(d ↔ R)`. -/
theorem rSaddle_factor_symm {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    ((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d * (rSaddle d R) ^ (-(R : ℝ)) =
      ((1 + rSaddle R d) / (1 - rSaddle R d)) ^ R * (rSaddle R d) ^ (-(d : ℝ)) := by
  have hr := rSaddle_mem_Ioo hd hR
  have hr' := rSaddle_mem_Ioo hR hd
  have h1 : ((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d = (rSaddle R d) ^ (-(d : ℝ)) := by
    rw [rSaddle_duality hd hR, one_div, Real.rpow_neg hr'.1.le, Real.rpow_natCast, inv_pow]
  have h2 : ((1 + rSaddle R d) / (1 - rSaddle R d)) ^ R = (rSaddle d R) ^ (-(R : ℝ)) := by
    rw [rSaddle_duality hR hd, one_div, Real.rpow_neg hr.1.le, Real.rpow_natCast, inv_pow]
  rw [h1, h2, mul_comm]

/-- Exact `(d ↔ R)` symmetry of the Delannoy resolvent domination ratio `Lambda_res d R = Lambda_res R d`. -/
theorem Lambda_res_symm {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    Lambda_res d R = Lambda_res R d := by
  unfold Lambda_res
  rw [delannoy_symm d R, mul_assoc, mul_assoc, rSaddle_factor_symm hd hR]

/-- Unconditional boundary Delannoy saddle bound `Lambda_res 1 R < e √(min(1, R)) = e` for all `R ≥ 1`. -/
theorem Lambda_res_one_left_lt_exp {R : ℕ} (hR : 1 ≤ R) :
    Lambda_res 1 R < Real.exp 1 * Real.sqrt (min (1 : ℝ) (R : ℝ)) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hmin : min (1 : ℝ) (R : ℝ) = 1 := min_eq_left hR1
  rw [hmin, Real.sqrt_one, mul_one]
  unfold Lambda_res
  rw [pow_one, delannoy_one_left]
  have hr := rSaddle_mem_Ioo le_rfl hR
  have h1 : (1 + rSaddle 1 R) / (1 - rSaddle 1 R) = Real.sqrt (1 + (R : ℝ) ^ 2) + (R : ℝ) := by
    rw [rSaddle_duality le_rfl hR, rSaddle_eq_div_add le_rfl, one_div_div]
    push_cast
    have hsq : (R : ℝ) ^ 2 + 1 ^ 2 = 1 + (R : ℝ) ^ 2 := by ring
    rw [hsq, div_one]
  have h2 : (rSaddle 1 R) ^ (-(R : ℝ)) = ((Real.sqrt (1 + (R : ℝ) ^ 2) + 1) / (R : ℝ)) ^ R := by
    rw [Real.rpow_neg hr.1.le, Real.rpow_natCast, ← inv_pow, rSaddle_eq_div_add hR, inv_div]
    push_cast
    have hsq : (1 : ℝ) ^ 2 + (R : ℝ) ^ 2 = 1 + (R : ℝ) ^ 2 := by ring
    rw [hsq]
  rw [h1, h2]
  set S := Real.sqrt (1 + (R : ℝ) ^ 2)
  have hS_lt : S < (R : ℝ) + 1 := by
    calc S < Real.sqrt (((R : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = (R : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hfac1_lt : (1 / ((2 * R + 1 : ℕ) : ℝ)) * (S + (R : ℝ)) < 1 := by
    have hden : (0 : ℝ) < (2 * R + 1 : ℕ) := by positivity
    rw [one_div, inv_mul_eq_div, div_lt_one hden]
    push_cast
    linarith
  have hfac1_pos : 0 < (1 / ((2 * R + 1 : ℕ) : ℝ)) * (S + (R : ℝ)) := by
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    positivity
  set x : ℝ := 1 / (R : ℝ)
  have hx0 : 0 < x := by positivity
  have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith
  have hbase_lt : (S + 1) / (R : ℝ) < Real.exp x := by
    have hrew : (S + 1) / (R : ℝ) = Real.sqrt (1 + x ^ 2) + x := by
      have hSrew : S / (R : ℝ) = Real.sqrt (1 + x ^ 2) := by
        rw [← Real.sqrt_sq hR0.le, ← Real.sqrt_div (by positivity)]
        congr 1
        simp only [x]
        field_simp [hR0.ne']
        ring
      rw [add_div, hSrew]
    rw [hrew]
    have hexpx : 1 + x ^ 2 / 2 ≤ Real.exp x - x := by linarith
    have hsq_lt : 1 + x ^ 2 < (Real.exp x - x) ^ 2 := by
      have hx4 : 0 < x ^ 4 / 4 := by positivity
      calc 1 + x ^ 2 < 1 + x ^ 2 + x ^ 4 / 4 := by linarith
        _ = (1 + x ^ 2 / 2) ^ 2 := by ring
        _ ≤ (Real.exp x - x) ^ 2 := pow_le_pow_left₀ (by positivity) hexpx 2
    have hsqrt_lt : Real.sqrt (1 + x ^ 2) < Real.exp x - x := by
      calc Real.sqrt (1 + x ^ 2) < Real.sqrt ((Real.exp x - x) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = Real.exp x - x := Real.sqrt_sq (by linarith [sq_nonneg x, hexpx])
    linarith
  have hfac2_lt : ((S + 1) / (R : ℝ)) ^ R < Real.exp 1 := by
    have hbase_nonneg : 0 ≤ (S + 1) / (R : ℝ) := by
      have : 0 ≤ S := Real.sqrt_nonneg _
      positivity
    calc ((S + 1) / (R : ℝ)) ^ R < (Real.exp x) ^ R :=
          pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega)
      _ = Real.exp ((R : ℝ) * x) := (Real.exp_nat_mul x R).symm
      _ = Real.exp 1 := by
          congr 1
          simp only [x]
          field_simp [hR0.ne']
  calc (1 / ((2 * R + 1 : ℕ) : ℝ)) * (S + (R : ℝ)) * ((S + 1) / (R : ℝ)) ^ R
      < 1 * Real.exp 1 :=
        mul_lt_mul'' hfac1_lt hfac2_lt hfac1_pos.le (by positivity)
    _ = Real.exp 1 := one_mul _

/-- Unconditional boundary Delannoy saddle bound `Lambda_res d 1 < e √(min(d, 1)) = e` for all `d ≥ 1`. -/
theorem Lambda_res_one_right_lt_exp {d : ℕ} (hd : 1 ≤ d) :
    Lambda_res d 1 < Real.exp 1 * Real.sqrt (min (d : ℝ) (1 : ℝ)) := by
  rw [Lambda_res_symm hd le_rfl, min_comm]
  exact Lambda_res_one_left_lt_exp hd

/-! ### 2.1. Unit Cubes, Continuous `ℓ₁^d` Balls, and the Delannoy Volume Sandwich -/

/-- Half-open unit cube `Q_x = x + [-1/2, 1/2)^d` centered at `x ∈ ℤ^d`. -/
noncomputable def unitCube (d : ℕ) (x : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun j : Fin d => Set.Ico ((x j : ℝ) - 1 / 2) ((x j : ℝ) + 1 / 2))

/-- Closed continuous `ℓ₁^d` cross-polytope `B_1^d(c, r) = {u ∈ ℝ^d : ∑_j |u_j - c_j| ≤ r}`. -/
def l1Ball (d : ℕ) (c : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {u : Fin d → ℝ | (∑ j : Fin d, |u j - c j|) ≤ r}

theorem measurableSet_unitCube (d : ℕ) (x : Fin d → ℤ) : MeasurableSet (unitCube d x) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem measurableSet_l1Ball (d : ℕ) (c : Fin d → ℝ) (r : ℝ) : MeasurableSet (l1Ball d c r) := by
  have hcont : Continuous (fun u : Fin d → ℝ => ∑ j : Fin d, |u j - c j|) := by fun_prop
  exact hcont.measurable measurableSet_Iic

theorem volume_unitCube (d : ℕ) (x : Fin d → ℤ) : volume (unitCube d x) = 1 := by
  unfold unitCube
  change Measure.pi (fun _ : Fin d => volume) _ = 1
  rw [Measure.pi_pi]
  have h1 : ∀ j : Fin d, volume (Set.Ico ((x j : ℝ) - 1 / 2) ((x j : ℝ) + 1 / 2)) = 1 := by
    intro j
    rw [Real.volume_Ico]
    ring_nf
    exact ENNReal.ofReal_one
  simp_rw [h1]
  simp

theorem mem_unitCube_iff_floor {d : ℕ} {x : Fin d → ℤ} {u : Fin d → ℝ} :
    u ∈ unitCube d x ↔ ∀ j : Fin d, ⌊u j + 1 / 2⌋ = x j := by
  simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico, Int.floor_eq_iff]
  refine forall_congr' (fun j => ?_)
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem pairwise_disjoint_unitCube (d : ℕ) :
    Pairwise (fun x y : Fin d → ℤ => Disjoint (unitCube d x) (unitCube d y)) := by
  intro x y hxy
  rw [Set.disjoint_left]
  intro u hux huy
  rw [mem_unitCube_iff_floor] at hux huy
  exact hxy (funext (fun j => (hux j).symm.trans (huy j)))

/-- Exact Lebesgue volume of the continuous `ℓ₁^d` ball:
`volume (B_1^d(c, r)) = (2 r)^d / d!` for all `r ≥ 0`. -/
theorem volume_l1Ball (d : ℕ) (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (l1Ball d c r) = ENNReal.ofReal ((2 * r) ^ d / (d.factorial : ℝ)) := by
  have htrans : volume (l1Ball d c r) = volume (l1Ball d 0 r) := by
    have hpre : l1Ball d c r = (fun u => u + (-c)) ⁻¹' l1Ball d 0 r := by
      ext u
      simp [l1Ball, sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right]
  rw [htrans]
  clear c htrans
  induction d generalizing r with
  | zero =>
    have huniv : l1Ball 0 0 r = Set.univ := by
      ext u
      simp [l1Ball, hr]
    rw [huniv]
    change Measure.pi (fun _ : Fin 0 => volume) Set.univ = _
    rw [Measure.pi_univ]
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let P : Set (ℝ × (Fin d → ℝ)) := {p | |p.1| + (∑ j : Fin d, |p.2 j|) ≤ r}
    have hPmeas : MeasurableSet P := by
      have hcont : Continuous (fun p : ℝ × (Fin d → ℝ) => |p.1| + ∑ j : Fin d, |p.2 j|) := by
        fun_prop
      exact hcont.measurable measurableSet_Iic
    have hpre : l1Ball (d + 1) 0 r = e ⁻¹' P := by
      ext u
      simp only [l1Ball, P, e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.sum_univ_succ, Pi.zero_apply, sub_zero]
      rfl
    rw [hpre, hmp.measure_preimage hPmeas.nullMeasurableSet, Measure.prod_apply hPmeas]
    have hslice :
        (fun t : ℝ => volume (Prod.mk t ⁻¹' P)) =
          (Set.Icc (-r) r).indicator
            (fun t : ℝ => ENNReal.ofReal ((2 * (r - |t|)) ^ d / (d.factorial : ℝ))) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-r) r
      · rw [Set.indicator_of_mem ht]
        have htr : |t| ≤ r := abs_le.mpr ht
        have hset : Prod.mk t ⁻¹' P = l1Ball d 0 (r - |t|) := by
          ext y
          change |t| + (∑ j : Fin d, |y j|) ≤ r ↔ (∑ j : Fin d, |y j - 0|) ≤ r - |t|
          simp only [sub_zero]
          constructor <;> intro h <;> linarith
        rw [hset, ih (sub_nonneg.mpr htr)]
      · rw [Set.indicator_of_notMem ht]
        have htr : r < |t| := not_le.mp (fun h => ht (abs_le.mp h))
        have hset : Prod.mk t ⁻¹' P = ∅ := by
          ext y
          change (|t| + (∑ j : Fin d, |y j|) ≤ r) ↔ False
          simp only [iff_false]
          have hsum : 0 ≤ ∑ j : Fin d, |y j| :=
            Finset.sum_nonneg (fun j _ => abs_nonneg _)
          linarith
        simp [hset]
    rw [hslice, lintegral_indicator measurableSet_Icc]
    let g : ℝ → ℝ := fun t => (2 * (r - |t|)) ^ d / (d.factorial : ℝ)
    have hg_cont : Continuous g := by
      unfold g
      fun_prop
    have hg_int : IntegrableOn g (Set.Icc (-r) r) volume :=
      hg_cont.integrableOn_Icc
    have hg_nonneg : ∀ t ∈ Set.Icc (-r) r, 0 ≤ g t := by
      intro t ht
      have htr : 0 ≤ r - |t| := sub_nonneg.mpr (abs_le.mpr ht)
      unfold g
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem measurableSet_Icc hg_nonneg),
      integral_Icc_eq_integral_Ioc (f := g) (μ := (volume : Measure ℝ)),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    congr 1
    have hsplit :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-r) 0)
        (hg_cont.intervalIntegrable (μ := volume) 0 r)).symm
    rw [hsplit]
    have hleft :
        (∫ t in (-r)..0, g t) = ∫ u in (0 : ℝ)..r, (2 * u) ^ d / (d.factorial : ℝ) := by
      have hcongr :
          ∫ t in (-r)..0, g t = ∫ t in (-r)..0, (2 * (t + r)) ^ d / (d.factorial : ℝ) := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at ht
        unfold g
        rw [abs_of_nonpos ht.2]
        ring_nf
      rw [hcongr]
      simpa using intervalIntegral.integral_comp_add_right
        (fun u : ℝ => (2 * u) ^ d / (d.factorial : ℝ)) r (a := -r) (b := 0)
    have hright :
        (∫ t in (0 : ℝ)..r, g t) = ∫ u in (0 : ℝ)..r, (2 * u) ^ d / (d.factorial : ℝ) := by
      have hcongr :
          ∫ t in (0 : ℝ)..r, g t = ∫ t in (0 : ℝ)..r, (2 * (r - t)) ^ d / (d.factorial : ℝ) := by
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le hr] at ht
        unfold g
        rw [abs_of_nonneg ht.1]
      rw [hcongr]
      simpa using intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (2 * u) ^ d / (d.factorial : ℝ)) r (a := 0) (b := r)
    rw [hleft, hright]
    have hpow :
        (∫ u in (0 : ℝ)..r, (2 * u) ^ d / (d.factorial : ℝ)) =
          ((2 : ℝ) ^ d / (d.factorial : ℝ)) * (r ^ (d + 1) / ((d + 1 : ℕ) : ℝ)) := by
      have hrew :
          (fun u : ℝ => (2 * u) ^ d / (d.factorial : ℝ)) =
            fun u : ℝ => ((2 : ℝ) ^ d / (d.factorial : ℝ)) * u ^ d := by
        ext u
        rw [mul_pow]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      push_cast
      rfl
    rw [hpow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma sub_pow_eq_sub_mul_geom_sum (b a : ℝ) (m : ℕ) :
    b ^ m - a ^ m = (b - a) * ∑ j ∈ Finset.range m, b ^ j * a ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    have hshift :
        (∑ k ∈ Finset.range n, b ^ (k + 1) * a ^ (n - (k + 1))) =
          b * ∑ k ∈ Finset.range n, b ^ k * a ^ (n - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsub : n - (k + 1) = n - 1 - k := by omega
      rw [hsub, pow_succ']
      ring
    rw [hshift, mul_add, ← mul_assoc, mul_comm (b - a) b, mul_assoc, ← ih]
    ring

/-- Polynomial trapezoidal secant step: for `n : ℕ` and `0 ≤ a`,
`(a + 2)^{n+1} - a^{n+1} ≤ (n + 1) * ((a + 2)^n + a^n)`. -/
private lemma pow_add_two_sub_le_secant (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (a + 2) ^ (n + 1) - a ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * ((a + 2) ^ n + a ^ n) := by
  set b := a + 2
  have hab : a ≤ b := by linarith
  have hgeom : b ^ (n + 1) - a ^ (n + 1) = 2 * ∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) := by
    have h := sub_pow_eq_sub_mul_geom_sum b a (n + 1)
    have hba : b - a = 2 := by ring
    simpa [hba] using h
  have hdouble :
      2 * (∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j)) =
        ∑ j ∈ Finset.range (n + 1), (b ^ j * a ^ (n - j) + b ^ (n - j) * a ^ j) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect (fun j => b ^ j * a ^ (n - j)) (n + 1)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : n + 1 - 1 - j = n - j := by omega
    rw [h1, Nat.sub_sub_self hjn]
  have hterm :
      ∀ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) + b ^ (n - j) * a ^ j ≤ b ^ n + a ^ n := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : 0 ≤ b ^ j - a ^ j := sub_nonneg.mpr (pow_le_pow_left₀ ha hab j)
    have h2 : 0 ≤ b ^ (n - j) - a ^ (n - j) := sub_nonneg.mpr (pow_le_pow_left₀ ha hab (n - j))
    have hprod : 0 ≤ (b ^ j - a ^ j) * (b ^ (n - j) - a ^ (n - j)) := mul_nonneg h1 h2
    have hbpow : b ^ j * b ^ (n - j) = b ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
    have hapow : a ^ j * a ^ (n - j) = a ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
    nlinarith [hprod, hbpow, hapow]
  rw [hgeom, hdouble]
  calc ∑ j ∈ Finset.range (n + 1), (b ^ j * a ^ (n - j) + b ^ (n - j) * a ^ j)
      ≤ ∑ _ ∈ Finset.range (n + 1), (b ^ n + a ^ n) := Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * (b ^ n + a ^ n) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Integer Delannoy lower bound via 4-line trapezoidal secant induction:
`(2 m)^d / d! ≤ D(d, m)` for all `d ≥ 1` and `m : ℕ`. -/
theorem delannoy_lower_volume_nat {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (2 * (m : ℝ)) ^ d / (d.factorial : ℝ) ≤ (delannoy d m : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction k generalizing m with
  | zero =>
    rw [delannoy_one_left]
    simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    push_cast
    linarith
  | succ n ih =>
    let V : ℕ → ℝ := fun j => (2 * (j : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)
    let W : ℕ → ℝ := fun j => (2 * (j : ℝ)) ^ (n + 2) / ((n + 2).factorial : ℝ)
    change W m ≤ (delannoy (n + 2) m : ℝ)
    have hV0 : V 0 = 0 := by
      dsimp [V]
      rw [Nat.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero n), zero_div]
    have hW0 : W 0 = 0 := by
      dsimp [W]
      rw [Nat.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero (n + 1)), zero_div]
    have hstep : ∀ j : ℕ, W (j + 1) - W j ≤ V (j + 1) + V j := by
      intro j
      have hsec := pow_add_two_sub_le_secant (n + 1) (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ))
      have hrew : 2 * ((j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by push_cast; ring
      have hfac2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (n + 1)]
        push_cast
        ring
      have hpos2 : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
      unfold W V
      rw [hrew, ← sub_div]
      calc ((2 * (j : ℝ) + 2) ^ (n + 2) - (2 * (j : ℝ)) ^ (n + 2)) / ((n + 2).factorial : ℝ)
          ≤ (((n + 2 : ℕ) : ℝ) * ((2 * (j : ℝ) + 2) ^ (n + 1) + (2 * (j : ℝ)) ^ (n + 1))) /
              ((n + 2).factorial : ℝ) :=
            div_le_div_of_nonneg_right hsec hpos2.le
        _ = (2 * (j : ℝ) + 2) ^ (n + 1) / ((n + 1).factorial : ℝ) +
              (2 * (j : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [hfac2]
            have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
            field_simp [hne, hfac1]
    have hsumV : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (V (j + 1) + V j)) = V k + 2 * ∑ j ∈ Finset.range k, V j := by
      intro k
      induction k with
      | zero => simp [hV0]
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, Finset.sum_range_succ]
        ring
    have htel : W m = ∑ j ∈ Finset.range m, (W (j + 1) - W j) := by
      rw [Finset.sum_range_sub W m, hW0, sub_zero]
    calc W m = ∑ j ∈ Finset.range m, (W (j + 1) - W j) := htel
      _ ≤ ∑ j ∈ Finset.range m, (V (j + 1) + V j) := Finset.sum_le_sum (fun j _ => hstep j)
      _ = V m + 2 * ∑ j ∈ Finset.range m, V j := hsumV m
      _ ≤ (delannoy (n + 1) m : ℝ) + 2 * ∑ j ∈ Finset.range m, (delannoy (n + 1) j : ℝ) := by
          gcongr
          · exact ih m
          · exact ih _
      _ = (delannoy (n + 2) m : ℝ) := by
          rw [delannoy_succ_eq_sum (n + 1) m]
          push_cast
          ring

/-- Integer Delannoy upper bound via disjoint unit-cube packing `⨆_{x ∈ B_1^d(m)} Q_x ⊆ B_1^d(m + d/2)`: `D(d, m) ≤ (2 m + d)^d / d!`. -/
theorem delannoy_upper_volume_nat (d m : ℕ) :
    (delannoy d m : ℝ) ≤ (2 * (m : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) := by
  have hsub :
      (⋃ x ∈ crossPolytope d m, unitCube d x) ⊆ l1Ball d 0 ((m : ℝ) + (d : ℝ) / 2) := by
    intro u hu
    simp only [Set.mem_iUnion, exists_prop] at hu
    rcases hu with ⟨x, hx, hux⟩
    rw [mem_crossPolytope_iff] at hx
    simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico] at hux
    change (∑ j : Fin d, |u j - 0|) ≤ (m : ℝ) + (d : ℝ) / 2
    simp only [sub_zero]
    have hj : ∀ j : Fin d, |u j| ≤ ((x j).natAbs : ℝ) + 1 / 2 := by
      intro j
      have hdiff : |u j - (x j : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [(hux j).1], by linarith [(hux j).2]⟩
      have hxj : |(x j : ℝ)| = ((x j).natAbs : ℝ) := by simp
      calc |u j| = |(x j : ℝ) + (u j - (x j : ℝ))| := by ring_nf
        _ ≤ |(x j : ℝ)| + |u j - (x j : ℝ)| := abs_add_le _ _
        _ ≤ ((x j).natAbs : ℝ) + 1 / 2 := by linarith [hxj, hdiff]
    calc ∑ j : Fin d, |u j|
        ≤ ∑ j : Fin d, (((x j).natAbs : ℝ) + 1 / 2) := Finset.sum_le_sum (fun j _ => hj j)
      _ = (∑ j : Fin d, ((x j).natAbs : ℝ)) + (d : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ (m : ℝ) + (d : ℝ) / 2 := by
          have hxm : (∑ j : Fin d, ((x j).natAbs : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hx
          linarith
  have hdisj :
      Set.PairwiseDisjoint (crossPolytope d m : Set (Fin d → ℤ)) (unitCube d) :=
    (pairwise_disjoint_unitCube d).set_pairwise _
  have hvol_union :
      volume (⋃ x ∈ crossPolytope d m, unitCube d x) = (delannoy d m : ENNReal) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_unitCube d x)]
    simp [volume_unitCube, delannoy]
  have hle_enn :
      (delannoy d m : ENNReal) ≤
        ENNReal.ofReal ((2 * ((m : ℝ) + (d : ℝ) / 2)) ^ d / (d.factorial : ℝ)) := by
    rw [← hvol_union, ← volume_l1Ball d 0 (by positivity)]
    exact measure_mono hsub
  have hrew : 2 * ((m : ℝ) + (d : ℝ) / 2) = 2 * (m : ℝ) + (d : ℝ) := by ring
  rw [hrew, ← ENNReal.ofReal_natCast] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- Full Repaired Delannoy Volume Sandwich: for all `d ≥ 1` and real `R ≥ 0`,
`(2 ⌊R⌋₊)^d / d! ≤ D(d, ⌊R⌋₊) ≤ (2 ⌊R⌋₊ + d)^d / d! ≤ (2 R + d)^d / d!`. -/
theorem delannoy_volume_sandwich {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    (2 * (⌊R⌋₊ : ℝ)) ^ d / (d.factorial : ℝ) ≤ (delannoy d ⌊R⌋₊ : ℝ) ∧
      (delannoy d ⌊R⌋₊ : ℝ) ≤ (2 * (⌊R⌋₊ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ∧
      (2 * (⌊R⌋₊ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ≤
        (2 * R + (d : ℝ)) ^ d / (d.factorial : ℝ) := by
  refine ⟨delannoy_lower_volume_nat hd ⌊R⌋₊, delannoy_upper_volume_nat d ⌊R⌋₊, ?_⟩
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  gcongr

/-! ### 2.2. Convolution, Maximal Operators, Abel Sphere Summation, & Pointwise Sandwich -/

/-- Discrete convolution `(G_τ^{⊗d} * f)(x) = ∑' y, G_τ^{⊗d}(y) f(x - y)` on `ℤ^d`. -/
noncomputable def gResolventConv (d : ℕ) (r : ℝ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑' y : (Fin d → ℤ), gResolventTensor d r y * f (x - y)

/-- Unaveraged discrete tensor-product resolvent maximal function
`G_*^{⊗d} f(x) = sup_{r ∈ (0, 1)} ‖(G_τ^{⊗d} * f)(x)‖ₑ` (`τ = r / (1 - r)² > 0`). -/
noncomputable def gResolventMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ENNReal :=
  ⨆ r : ℝ, ⨆ _ : r ∈ Set.Ioo (0 : ℝ) 1, ‖gResolventConv d r f x‖ₑ

/-- Nonnegative tensor-product resolvent maximal function
`G_*^{⊗d} |f|(x) = sup_{r ∈ (0, 1)} ∑' y, G_τ^{⊗d}(y) ‖f(x - y)‖ₑ`. -/
noncomputable def gResolventMaximalAbs (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ENNReal :=
  ⨆ r : ℝ, ⨆ _ : r ∈ Set.Ioo (0 : ℝ) 1,
    ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ

/-- Centered discrete `ℓ₁^d` cross-polytope average
`A_R f(x) = D(d, R)⁻¹ ∑_{y ∈ B_1^d(R)} |f(x - y)|`. -/
noncomputable def crossPolytopeAvg (d R : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  (1 / (delannoy d R : ℝ)) * ∑ y ∈ crossPolytope d R, |f (x - y)|

/-- Restricted-radius discrete cross-polytope maximal operator
`M_{*, E, B_1^d}^{ℤ^d} f(x) = sup_{R ∈ E, R ≥ 0} A_{⌊R⌋₊} f(x)`. -/
noncomputable def crossPolytopeMaximalOn (d : ℕ) (E : Set ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ENNReal :=
  ⨆ R : ℝ, ⨆ _ : R ∈ E, ⨆ _ : 0 ≤ R, ENNReal.ofReal (crossPolytopeAvg d ⌊R⌋₊ f x)

/-- Full-radius discrete cross-polytope maximal operator `M_{*, B_1^d}^{ℤ^d} f(x)`. -/
noncomputable def crossPolytopeMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ENNReal :=
  ⨆ R : ℕ, ENNReal.ofReal (crossPolytopeAvg d R f x)

theorem crossPolytopeAvg_nonneg (d R : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    0 ≤ crossPolytopeAvg d R f x := by
  unfold crossPolytopeAvg
  have hpos : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem crossPolytopeMaximalOn_le_crossPolytopeMaximal (d : ℕ) (E : Set ℝ)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    crossPolytopeMaximalOn d E f x ≤ crossPolytopeMaximal d f x := by
  unfold crossPolytopeMaximalOn crossPolytopeMaximal
  refine iSup₂_le (fun R _ => iSup_le (fun _ => ?_))
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (crossPolytopeAvg d m f x)) ⌊R⌋₊

theorem gResolventMaximal_le_abs (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    gResolventMaximal d f x ≤ gResolventMaximalAbs d f x := by
  unfold gResolventMaximal gResolventMaximalAbs
  refine iSup₂_mono (fun r hr => ?_)
  unfold gResolventConv
  calc ‖∑' y : (Fin d → ℤ), gResolventTensor d r y * f (x - y)‖ₑ
      ≤ ∑' y : (Fin d → ℤ), ‖gResolventTensor d r y * f (x - y)‖ₑ := eNorm_tsum_le_tsum_eNorm
    _ = ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ := by
        congr 1; ext y
        rw [eNorm_mul, Real.eNorm_eq_ofReal (gResolventTensor_nonneg hr d y)]

private lemma tsum_ite_ge_eq_shift (m : ℕ) (g : ℕ → ENNReal) :
    (∑' R : ℕ, if m ≤ R then g R else 0) = ∑' k : ℕ, g (m + k) := by
  let eqv : ℕ ≃ Set.Ici m :=
    { toFun := fun k => ⟨m + k, Nat.le_add_right m k⟩
      invFun := fun R => R.1 - m
      left_inv := fun k => Nat.add_sub_cancel_left m k
      right_inv := fun ⟨R, hR⟩ => Subtype.ext (Nat.add_sub_of_le hR) }
  have hind : (fun R : ℕ => if m ≤ R then g R else 0) = (Set.Ici m).indicator g := by
    ext R
    by_cases h : m ≤ R <;> simp [Set.mem_Ici, h]
  rw [hind, ← tsum_subtype (Set.Ici m) g, ← eqv.tsum_eq]
  rfl

/-- Abel summation by parts identity along `ℓ₁^d` spheres:
`∑' y, G_τ^{⊗d}(y) F(y) = ((1 - r)/(1 + r))^d ∑' R : ℕ, (1 - r) r^R ∑_{y ∈ B_1^d(R)} F(y)`. -/
theorem abel_sphere_tsum_gResolventTensor (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (F : (Fin d → ℤ) → ENNReal) :
    (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * F y) =
      ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
        ∑' R : ℕ, ENNReal.ofReal ((1 - r) * r ^ R) * ∑ y ∈ crossPolytope d R, F y := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hgeom : ∀ m : ℕ,
      ENNReal.ofReal (r ^ m) =
        ∑' R : ℕ, if m ≤ R then ENNReal.ofReal ((1 - r) * r ^ R) else 0 := by
    intro m
    have hshift :
        HasSum (fun k : ℕ => (1 - r) * r ^ (m + k)) (r ^ m) := by
      have hg := (hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left ((1 - r) * r ^ m)
      have hval : ((1 - r) * r ^ m) * (1 - r)⁻¹ = r ^ m := by
        field_simp [h1r.ne']
      simpa [pow_add, mul_assoc, hval] using hg
    have hnn : ∀ k : ℕ, 0 ≤ (1 - r) * r ^ (m + k) :=
      fun k => mul_nonneg h1r.le (pow_nonneg hr.1.le _)
    have henn :
        (∑' k : ℕ, ENNReal.ofReal ((1 - r) * r ^ (m + k))) = ENNReal.ofReal (r ^ m) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hshift.summable, hshift.tsum_eq]
    rw [tsum_ite_ge_eq_shift m (fun R => ENNReal.ofReal ((1 - r) * r ^ R)), henn]
  have h1p : 0 < 1 + r := by linarith [hr.1]
  have hlhs :
      (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * F y) =
        ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
          ∑' y : (Fin d → ℤ),
            ∑' R : ℕ, if y ∈ crossPolytope d R then ENNReal.ofReal ((1 - r) * r ^ R) * F y else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr (fun y => ?_)
    rw [gResolventTensor_eq, ENNReal.ofReal_mul (by positivity), mul_assoc,
      hgeom (∑ j : Fin d, (y j).natAbs), ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr (fun R => ?_)
    by_cases hy : y ∈ crossPolytope d R
    · have hm : (∑ j : Fin d, (y j).natAbs) ≤ R := mem_crossPolytope_iff.mp hy
      simp [hy, hm]
    · have hm : ¬ (∑ j : Fin d, (y j).natAbs) ≤ R := fun h => hy (mem_crossPolytope_iff.mpr h)
      simp [hy, hm]
  rw [hlhs, tsum_comm]
  congr 1
  refine tsum_congr (fun R => ?_)
  rw [tsum_eq_sum (s := crossPolytope d R) (fun y hy => by simp [hy]), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  simp [hy]

/-- Exact generating-function normalization along `ℓ₁^d` cross-polytopes:
`((1 - r)/(1 + r))^d ∑' R : ℕ, (1 - r) r^R D(d, R) = 1`. -/
theorem abel_delannoy_normalization (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
      (∑' R : ℕ, ENNReal.ofReal ((1 - r) * r ^ R) * (delannoy d R : ENNReal)) = 1 := by
  have h := abel_sphere_tsum_gResolventTensor d hr (fun _ => 1)
  have hlhs :
      (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * 1) = 1 := by
    simp only [mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (gResolventTensor_nonneg hr d)
      (summable_gResolventTensor d hr), tsum_gResolventTensor d hr, ENNReal.ofReal_one]
  rw [hlhs] at h
  simpa [delannoy] using h.symm

/-- Unconditional lower maximal sandwich:
`(G_τ^{⊗d} * |f|)(x) ≤ M_{*, B_1^d}^{ℤ^d} f(x)` and `G_*^{⊗d} |f|(x) ≤ M_{*, B_1^d}^{ℤ^d} f(x)`
for every `f : ℤ^d → ℝ` and `x ∈ ℤ^d`. -/
theorem gResolventConv_le_crossPolytopeMaximal (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ) ≤
      crossPolytopeMaximal d f x := by
  rw [abel_sphere_tsum_gResolventTensor d hr (fun y => ‖f (x - y)‖ₑ)]
  have hR : ∀ R : ℕ,
      (∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ) ≤
        (delannoy d R : ENNReal) * crossPolytopeMaximal d f x := by
    intro R
    have hsum :
        (∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ) =
          (delannoy d R : ENNReal) * ENNReal.ofReal (crossPolytopeAvg d R f x) := by
      have hdpos : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
      have hreal :
          (∑ y ∈ crossPolytope d R, |f (x - y)|) =
            (delannoy d R : ℝ) * crossPolytopeAvg d R f x := by
        unfold crossPolytopeAvg
        field_simp [hdpos.ne']
      have henn :
          (∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ) =
            ENNReal.ofReal (∑ y ∈ crossPolytope d R, |f (x - y)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Real.eNorm_eq_ofReal_abs]
      rw [henn, hreal, ENNReal.ofReal_mul hdpos.le, ENNReal.ofReal_natCast]
    rw [hsum]
    gcongr
    exact le_iSup (fun m : ℕ => ENNReal.ofReal (crossPolytopeAvg d m f x)) R
  calc ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
        ∑' R : ℕ, ENNReal.ofReal ((1 - r) * r ^ R) * ∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ
      ≤ ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
          ∑' R : ℕ, ENNReal.ofReal ((1 - r) * r ^ R) *
            ((delannoy d R : ENNReal) * crossPolytopeMaximal d f x) := by
        gcongr with R
        exact hR R
    _ = (ENNReal.ofReal (((1 - r) / (1 + r)) ^ d) *
          ∑' R : ℕ, ENNReal.ofReal ((1 - r) * r ^ R) * (delannoy d R : ENNReal)) *
          crossPolytopeMaximal d f x := by
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, ← mul_assoc]
    _ = crossPolytopeMaximal d f x := by
        rw [abel_delannoy_normalization d hr, one_mul]

theorem gResolventMaximalAbs_le_crossPolytopeMaximal (d : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    gResolventMaximalAbs d f x ≤ crossPolytopeMaximal d f x :=
  iSup₂_le (fun _ hr => gResolventConv_le_crossPolytopeMaximal d hr f x)

/-- Pointwise evaluation bound `‖f(x)‖ₑ ≤ G_*^{⊗d} |f|(x)` via `r ↓ 0` (`y = 0` term). -/
theorem enorm_le_gResolventMaximalAbs (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    ‖f x‖ₑ ≤ gResolventMaximalAbs d f x := by
  by_cases htop : gResolventMaximalAbs d f x = ⊤
  · rw [htop]
    exact le_top
  have hsingle : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - r) / (1 + r)) ^ d * |f x| ≤ (gResolventMaximalAbs d f x).toReal := by
    intro r hr
    have h0 : gResolventTensor d r 0 = ((1 - r) / (1 + r)) ^ d := by
      simp [gResolventTensor_eq]
    have h1p : 0 < 1 + r := by linarith [hr.1]
    have h1m : 0 < 1 - r := sub_pos.mpr hr.2
    have henn :
        ENNReal.ofReal (((1 - r) / (1 + r)) ^ d * |f x|) ≤ gResolventMaximalAbs d f x := by
      calc ENNReal.ofReal (((1 - r) / (1 + r)) ^ d * |f x|)
          = ENNReal.ofReal (gResolventTensor d r 0) * ‖f (x - 0)‖ₑ := by
              rw [h0, sub_zero, ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs]
        _ ≤ ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ :=
              le_tsum (fun y : Fin d → ℤ =>
                ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ) 0
        _ ≤ gResolventMaximalAbs d f x :=
              le_iSup₂ (f := fun r (_ : r ∈ Set.Ioo (0 : ℝ) 1) =>
                ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ) r hr
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp henn
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hcont : ContinuousAt (fun r : ℝ => ((1 - r) / (1 + r)) ^ d * |f x|) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun r : ℝ => ((1 - r) / (1 + r)) ^ d * |f x|) (𝓝 0) (𝓝 |f x|) := by
    simpa using hcont.tendsto
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hlim ε hε) with ⟨δ, hδ, hball⟩
  set r₀ := min (δ / 2) (1 / 2)
  have hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hd₀ : r₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hr₀.1]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd_lt : dist (((1 - r₀) / (1 + r₀)) ^ d * |f x|) |f x| < ε := hball hd₀
  rw [Real.dist_eq] at hd_lt
  have hclose := abs_lt.mp hd_lt
  linarith [hsingle r₀ hr₀, hclose.1]

/-- Unconditional pointwise indicator bound inside `B_1^d(R) ∩ ℤ^d`:
`1 / D(d, R) ≤ Lambda_res d R * G_{τ(d, R)}^{⊗d}(x)` for every `x ∈ crossPolytope d R`. -/
theorem inv_delannoy_le_Lambda_res_mul_gResolventTensor {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    {x : Fin d → ℤ} (hx : x ∈ crossPolytope d R) :
    1 / (delannoy d R : ℝ) ≤ Lambda_res d R * gResolventTensor d (rSaddle d R) x := by
  have hr := rSaddle_mem_Ioo hd hR
  have hnorm : (∑ j : Fin d, (x j).natAbs) ≤ R := mem_crossPolytope_iff.mp hx
  have hpow : (rSaddle d R) ^ R ≤ (rSaddle d R) ^ (∑ j : Fin d, (x j).natAbs) :=
    pow_le_pow_of_le_one hr.1.le hr.2.le hnorm
  have h1m : 1 - rSaddle d R ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have h1p : 1 + rSaddle d R ≠ 0 := by linarith [hr.1]
  have hLpos : 0 < Lambda_res d R := by
    unfold Lambda_res
    have hdpos : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
    have hbase : 0 < (1 + rSaddle d R) / (1 - rSaddle d R) :=
      div_pos (by linarith [hr.1]) (sub_pos.mpr hr.2)
    have hrpow : 0 < (rSaddle d R) ^ (-(R : ℝ)) := Real.rpow_pos_of_pos hr.1 _
    positivity
  have hexact :
      Lambda_res d R * (((1 - rSaddle d R) / (1 + rSaddle d R)) ^ d * (rSaddle d R) ^ R) =
        1 / (delannoy d R : ℝ) := by
    unfold Lambda_res
    rw [Real.rpow_neg hr.1.le, Real.rpow_natCast]
    have hpow_ne : (rSaddle d R) ^ R ≠ 0 := pow_ne_zero R hr.1.ne'
    have hfrac1 : ((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d *
        ((1 - rSaddle d R) / (1 + rSaddle d R)) ^ d = 1 := by
      rw [← mul_pow]
      have : ((1 + rSaddle d R) / (1 - rSaddle d R)) * ((1 - rSaddle d R) / (1 + rSaddle d R)) = 1 := by
        field_simp [h1m, h1p]
      rw [this, one_pow]
    calc 1 / (delannoy d R : ℝ) * ((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d *
          ((rSaddle d R) ^ R)⁻¹ * (((1 - rSaddle d R) / (1 + rSaddle d R)) ^ d * (rSaddle d R) ^ R)
        = (1 / (delannoy d R : ℝ)) *
            (((1 + rSaddle d R) / (1 - rSaddle d R)) ^ d * ((1 - rSaddle d R) / (1 + rSaddle d R)) ^ d) *
            (((rSaddle d R) ^ R)⁻¹ * (rSaddle d R) ^ R) := by ring
      _ = 1 / (delannoy d R : ℝ) := by rw [hfrac1, inv_mul_cancel₀ hpow_ne, mul_one, mul_one]
  rw [← hexact, gResolventTensor_eq]
  have h1m_pos : 0 < 1 - rSaddle d R := sub_pos.mpr hr.2
  have h1p_pos : 0 < 1 + rSaddle d R := by linarith [hr.1]
  gcongr

/-- Explicit uniform Delannoy saddle ratio predicate (derived from
Kosz, Niksiński, & Wróbel 2026 Theorem 1.4, `eq. (1.5)`, p. 2, with benchmarked sharp constant
`C_* = Real.exp 1`). -/
def DelannoySaddleBound (C_star : ℝ) : Prop :=
  0 < C_star ∧ ∀ d R : ℕ, 1 ≤ d → 1 ≤ R →
    Lambda_res d R ≤ C_star * Real.sqrt (min (d : ℝ) (R : ℝ))

theorem one_le_of_delannoySaddleBound {C_star : ℝ} (hSaddle : DelannoySaddleBound C_star) :
    1 ≤ C_star := by
  have h11 := hSaddle.2 1 1 le_rfl le_rfl
  simp only [Nat.cast_one, min_self, Real.sqrt_one, mul_one] at h11
  have hL11 : 1 ≤ Lambda_res 1 1 := by
    unfold Lambda_res
    rw [delannoy_one_left, pow_one, rSaddle_duality le_rfl le_rfl]
    have hr := rSaddle_mem_Ioo le_rfl le_rfl
    rw [Real.rpow_neg hr.1.le, Real.rpow_natCast, pow_one, rSaddle_eq_div_add le_rfl]
    push_cast
    have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 2 := by norm_num
    rw [hsq]
    field_simp
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [h2, hsq2]
  linarith

/-- Pointwise cross-polytope indicator domination. -/
theorem indicator_crossPolytope_le_gResolventTensor {C_star : ℝ}
    (hSaddle : DelannoySaddleBound C_star) {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    (x : Fin d → ℤ) :
    (1 / (delannoy d R : ℝ)) *
        ((crossPolytope d R : Set (Fin d → ℤ)).indicator (fun _ => (1 : ℝ)) x) ≤
      C_star * Real.sqrt (min (d : ℝ) (R : ℝ)) * gResolventTensor d (rSaddle d R) x := by
  have hr := rSaddle_mem_Ioo hd hR
  have hgpos := gResolventTensor_pos hr d x
  by_cases hx : x ∈ crossPolytope d R
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), mul_one]
    calc 1 / (delannoy d R : ℝ)
        ≤ Lambda_res d R * gResolventTensor d (rSaddle d R) x :=
          inv_delannoy_le_Lambda_res_mul_gResolventTensor hd hR hx
      _ ≤ C_star * Real.sqrt (min (d : ℝ) (R : ℝ)) * gResolventTensor d (rSaddle d R) x := by
          gcongr
          exact hSaddle.2 d R hd hR
  · rw [Set.indicator_of_notMem (fun h => hx (Finset.mem_coe.mp h)), mul_zero]
    have hC := hSaddle.1
    positivity

/-- Restricted-radius cross-polytope maximal domination:
for every `d ≥ 1`, `R_max ≥ 0`, radius set `E` with `∀ R ∈ E, R ≤ R_max`, and `f : ℤ^d → ℝ`,
`M_{*, E, B_1^d}^{ℤ^d} f(x) ≤ C_* √(min(d, max(1, R_max))) G_*^{⊗d} |f|(x)`. -/
theorem crossPolytopeMaximalOn_le_gResolventMaximalAbs {C_star : ℝ}
    (hSaddle : DelannoySaddleBound C_star) {d : ℕ} (hd : 1 ≤ d) {E : Set ℝ} {R_max : ℝ}
    (hE : ∀ R ∈ E, R ≤ R_max) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    crossPolytopeMaximalOn d E f x ≤
      ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
        gResolventMaximalAbs d f x := by
  unfold crossPolytopeMaximalOn
  refine iSup₂_le (fun R hRE => iSup_le (fun hR0 => ?_))
  set m := ⌊R⌋₊
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0]
    have havg0 : ENNReal.ofReal (crossPolytopeAvg d 0 f x) = ‖f x‖ₑ := by
      have hc0 : crossPolytope d 0 = {0} := by
        ext y
        simp only [mem_crossPolytope_iff, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
          forall_true_left, Int.natAbs_eq_zero, Finset.mem_singleton]
        exact ⟨fun hy => funext hy, fun hy j => by simp [hy]⟩
      simp [crossPolytopeAvg, delannoy_zero_right, hc0, Real.eNorm_eq_ofReal_abs]
    rw [havg0]
    have hC1 : 1 ≤ C_star := one_le_of_delannoySaddleBound hSaddle
    have hmin1 : (1 : ℝ) ≤ min (d : ℝ) (max 1 R_max) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact le_min hd1 (le_max_left 1 R_max)
    have hsqrt1 : 1 ≤ Real.sqrt (min (d : ℝ) (max 1 R_max)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (min (d : ℝ) (max 1 R_max)) := Real.sqrt_le_sqrt hmin1
    have hprod1 : (1 : ENNReal) ≤ ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ‖f x‖ₑ = 1 * ‖f x‖ₑ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            gResolventMaximalAbs d f x :=
          mul_le_mul' hprod1 (enorm_le_gResolventMaximalAbs d f x)
  · have hm1 : 1 ≤ m := hmpos
    have hr := rSaddle_mem_Ioo hd hm1
    have hm_le_Rmax : (m : ℝ) ≤ max 1 R_max :=
      le_trans (Nat.floor_le hR0) (le_trans (hE R hRE) (le_max_right 1 R_max))
    have hmin_le : min (d : ℝ) (m : ℝ) ≤ min (d : ℝ) (max 1 R_max) :=
      min_le_min_left (d : ℝ) hm_le_Rmax
    have hterm : ∀ y ∈ crossPolytope d m,
        ENNReal.ofReal ((1 / (delannoy d m : ℝ)) * |f (x - y)|) ≤
          ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            (ENNReal.ofReal (gResolventTensor d (rSaddle d m) y) * ‖f (x - y)‖ₑ) := by
      intro y hy
      have hind := indicator_crossPolytope_le_gResolventTensor hSaddle hd hm1 y
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hy), mul_one] at hind
      have hcoef :
          1 / (delannoy d m : ℝ) ≤
            C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) *
              gResolventTensor d (rSaddle d m) y := by
        have hgpos := gResolventTensor_pos hr d y
        have hC := hSaddle.1
        calc 1 / (delannoy d m : ℝ)
            ≤ C_star * Real.sqrt (min (d : ℝ) (m : ℝ)) * gResolventTensor d (rSaddle d m) y := hind
          _ ≤ C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) *
                gResolventTensor d (rSaddle d m) y := by
              gcongr
      rw [ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hSaddle.1.le (Real.sqrt_nonneg _))]
      gcongr
    have havg :
        ENNReal.ofReal (crossPolytopeAvg d m f x) =
          ∑ y ∈ crossPolytope d m, ENNReal.ofReal ((1 / (delannoy d m : ℝ)) * |f (x - y)|) := by
      unfold crossPolytopeAvg
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    rw [havg]
    calc ∑ y ∈ crossPolytope d m, ENNReal.ofReal ((1 / (delannoy d m : ℝ)) * |f (x - y)|)
        ≤ ∑ y ∈ crossPolytope d m,
            ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
              (ENNReal.ofReal (gResolventTensor d (rSaddle d m) y) * ‖f (x - y)‖ₑ) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            ∑ y ∈ crossPolytope d m,
              ENNReal.ofReal (gResolventTensor d (rSaddle d m) y) * ‖f (x - y)‖ₑ := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            ∑' y : (Fin d → ℤ),
              ENNReal.ofReal (gResolventTensor d (rSaddle d m) y) * ‖f (x - y)‖ₑ := by
          gcongr
          exact sum_le_tsum (crossPolytope d m)
      _ ≤ ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            gResolventMaximalAbs d f x := by
          gcongr
          exact le_iSup₂ (f := fun r (_ : r ∈ Set.Ioo (0 : ℝ) 1) =>
            ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ)
            (rSaddle d m) hr

/-- Full-radius cross-polytope maximal domination:
`M_{*, B_1^d}^{ℤ^d} f(x) ≤ C_* √d G_*^{⊗d} |f|(x)`. -/
theorem crossPolytopeMaximal_le_gResolventMaximalAbs {C_star : ℝ}
    (hSaddle : DelannoySaddleBound C_star) {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    crossPolytopeMaximal d f x ≤
      ENNReal.ofReal (C_star * Real.sqrt (d : ℝ)) * gResolventMaximalAbs d f x := by
  unfold crossPolytopeMaximal
  refine iSup_le (fun R => ?_)
  have h := crossPolytopeMaximalOn_le_gResolventMaximalAbs hSaddle hd (E := {(R : ℝ)})
    (R_max := (R : ℝ)) (fun _ hR => le_of_eq hR) f x
  have hsingle : ENNReal.ofReal (crossPolytopeAvg d R f x) ≤ crossPolytopeMaximalOn d {(R : ℝ)} f x := by
    unfold crossPolytopeMaximalOn
    have hfl : ⌊(R : ℝ)⌋₊ = R := Nat.floor_natCast R
    calc ENNReal.ofReal (crossPolytopeAvg d R f x)
        = ENNReal.ofReal (crossPolytopeAvg d ⌊(R : ℝ)⌋₊ f x) := by rw [hfl]
      _ ≤ ⨆ r : ℝ, ⨆ _ : r ∈ ({(R : ℝ)} : Set ℝ), ⨆ _ : 0 ≤ r,
            ENNReal.ofReal (crossPolytopeAvg d ⌊r⌋₊ f x) := by
          exact le_iSup₂_of_le (R : ℝ) (Set.mem_singleton _)
            (le_iSup_of_le (Nat.cast_nonneg R) le_rfl)
  have hmin : min (d : ℝ) (max 1 (R : ℝ)) ≤ (d : ℝ) := min_le_left _ _
  have hC := hSaddle.1
  calc ENNReal.ofReal (crossPolytopeAvg d R f x)
      ≤ crossPolytopeMaximalOn d {(R : ℝ)} f x := hsingle
    _ ≤ ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 (R : ℝ)))) *
          gResolventMaximalAbs d f x := h
    _ ≤ ENNReal.ofReal (C_star * Real.sqrt (d : ℝ)) * gResolventMaximalAbs d f x := by
        gcongr

/-! ## 3. Dimension-Free `ℓ^p(ℤ^d)` Norm `≤ p'` & Cross-Polytope `ℓ^p` / Weak-`(1, 1)` Bounds -/

/-! ### 3.1. Coordinatewise Fubini Lift & Probability-Mixture Minkowski/Hölder Lift -/

/-- Explicit fiberwise splitting `(Fin d → ℤ) ≃ ℤ × ({i : Fin d // i ≠ j} → ℤ)` along coordinate `j`. -/
def piSplitAtEquiv (d : ℕ) (j : Fin d) :
    (Fin d → ℤ) ≃ ℤ × ({i : Fin d // i ≠ j} → ℤ) where
  toFun x := (x j, fun i => x i.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases h : i = j <;> simp [h]
  right_inv p := by
    rcases p with ⟨k, y⟩
    refine Prod.ext (by simp) (funext (fun i => ?_))
    simp [i.2]

/-- Fiberwise lift of a 1D operator `T1 : (ℤ → ℝ) → ℤ → ENNReal` along coordinate `j : Fin d`. -/
def liftCoord1D (d : ℕ) (j : Fin d) (T1 : (ℤ → ℝ) → ℤ → ENNReal)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ENNReal :=
  T1 (fun k : ℤ => f (Function.update x j k)) (x j)

/-- Unconditional 1D-to-`ℤ^d` coordinatewise Fubini lift (`1 < p < ∞`, `p' = p / (p - 1)`):
any 1D operator along coordinate `j` with `ℓ^p(ℤ)` norm `≤ p'` lifts to `ℓ^p(ℤ^d)` with the
identical dimension-free constant `p'`. -/
theorem liftCoord1D_tsum_rpow_le (d : ℕ) (j : Fin d) (T1 : (ℤ → ℝ) → ℤ → ENNReal)
    {p : ℝ} (_hp : 1 < p)
    (hT1 : ∀ g : ℤ → ℝ,
      (∑' k : ℤ, (T1 g k) ^ p) ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' k : ℤ, ‖g k‖ₑ ^ p)
    (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ), (liftCoord1D d j T1 f x) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p := by
  let e := (piSplitAtEquiv d j).symm
  have hupd : ∀ (k m : ℤ) (y : {i : Fin d // i ≠ j} → ℤ),
      Function.update (e (k, y)) j m = e (m, y) := by
    intro k m y
    ext i
    by_cases h : i = j
    · subst h
      simp [e, piSplitAtEquiv]
    · simp [e, piSplitAtEquiv, h]
  rw [← e.tsum_eq, ← e.tsum_eq (fun x => ‖f x‖ₑ ^ p),
    tsum_prod (f := fun k y => (liftCoord1D d j T1 f (e (k, y))) ^ p),
    tsum_prod (f := fun k y => ‖f (e (k, y))‖ₑ ^ p),
    tsum_comm, tsum_comm (f := fun k y => ‖f (e (k, y))‖ₑ ^ p)]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum (fun y => ?_)
  have hlhs :
      (∑' k : ℤ, (liftCoord1D d j T1 f (e (k, y))) ^ p) =
        ∑' k : ℤ, (T1 (fun m : ℤ => f (e (m, y))) k) ^ p := by
    refine tsum_congr (fun k => ?_)
    have hxj : e (k, y) j = k := by simp [e, piSplitAtEquiv]
    unfold liftCoord1D
    simp_rw [hupd k _ y, hxj]
  rw [hlhs]
  exact hT1 (fun m => f (e (m, y)))

private lemma aestronglyMeasurable_real_discrete {d : ℕ} (g : (Fin d → ℤ) → ℝ) :
    AEStronglyMeasurable g Measure.count :=
  (measurable_of_countable g).aestronglyMeasurable

private lemma aestronglyMeasurable_ennreal_discrete {d : ℕ} (g : (Fin d → ℤ) → ENNReal) :
    AEStronglyMeasurable g Measure.count :=
  (measurable_of_countable g).aestronglyMeasurable

/-- `eLpNorm` formulation of the 1D-to-`ℤ^d` Fubini lift (`1 < p < ∞`, `p' = p / (p - 1)`). -/
theorem liftCoord1D_eLpNorm_le (d : ℕ) (j : Fin d) (T1 : (ℤ → ℝ) → ℤ → ENNReal)
    {p : ℝ} (hp : 1 < p)
    (hT1 : ∀ g : ℤ → ℝ,
      (∑' k : ℤ, (T1 g k) ^ p) ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' k : ℤ, ‖g k‖ₑ ^ p)
    (f : (Fin d → ℤ) → ℝ) :
    eLpNorm (liftCoord1D d j T1 f) (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) Measure.count := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr hp0 |>.ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
      (aestronglyMeasurable_ennreal_discrete _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
      (aestronglyMeasurable_real_discrete _),
    ENNReal.toReal_ofReal hp0.le, lintegral_count, lintegral_count]
  have henorm : ∀ a : ENNReal, ‖a‖ₑ = a := fun _ => rfl
  simp only [henorm]
  have htsum := liftCoord1D_tsum_rpow_le d j T1 hp hT1 f
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
  calc (∑' x : (Fin d → ℤ), (liftCoord1D d j T1 f x) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htsum (by positivity)
    _ = (ENNReal.ofReal ((p / (p - 1)) ^ p)) ^ (1 / p) *
          (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (p / (p - 1)) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) := by
        congr 1
        rw [← ENNReal.ofReal_rpow_of_nonneg hq0 hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- `p = ∞` (`ℓ^∞`) coordinatewise lift with exact constant `1`. -/
theorem liftCoord1D_iSup_le (d : ℕ) (j : Fin d) (T1 : (ℤ → ℝ) → ℤ → ENNReal)
    (hT1 : ∀ g : ℤ → ℝ, (⨆ k : ℤ, T1 g k) ≤ ⨆ k : ℤ, ‖g k‖ₑ)
    (f : (Fin d → ℤ) → ℝ) :
    (⨆ x : (Fin d → ℤ), liftCoord1D d j T1 f x) ≤ ⨆ x : (Fin d → ℤ), ‖f x‖ₑ := by
  refine iSup_le (fun x => ?_)
  calc liftCoord1D d j T1 f x
      ≤ ⨆ k : ℤ, T1 (fun m : ℤ => f (Function.update x j m)) k :=
        le_iSup (fun k : ℤ => T1 (fun m : ℤ => f (Function.update x j m)) k) (x j)
    _ ≤ ⨆ k : ℤ, ‖f (Function.update x j k)‖ₑ :=
        hT1 (fun m => f (Function.update x j m))
    _ ≤ ⨆ y : (Fin d → ℤ), ‖f y‖ₑ :=
        iSup_le (fun k => le_iSup (fun y : Fin d → ℤ => ‖f y‖ₑ) (Function.update x j k))

/-- Exact `ℓ^∞(ℤ^d)` isometry `sup_x G_*^{⊗d} |f|(x) = sup_x ‖f(x)‖ₑ` (`p' = 1` at `p = ∞` in
Minkowski integral inequality). -/
theorem gResolventMaximalAbs_iSup_eq (d : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (⨆ x : (Fin d → ℤ), gResolventMaximalAbs d f x) = ⨆ x : (Fin d → ℤ), ‖f x‖ₑ := by
  refine le_antisymm ?_ (iSup_mono (enorm_le_gResolventMaximalAbs d f))
  refine iSup_le (fun x => iSup₂_le (fun r hr => ?_))
  calc ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * ‖f (x - y)‖ₑ
      ≤ ∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y) * (⨆ z : (Fin d → ℤ), ‖f z‖ₑ) := by
        refine tsum_le_tsum (fun y => ?_)
        gcongr
        exact le_iSup (fun z : (Fin d → ℤ) => ‖f z‖ₑ) (x - y)
    _ = (∑' y : (Fin d → ℤ), ENNReal.ofReal (gResolventTensor d r y)) *
          (⨆ z : (Fin d → ℤ), ‖f z‖ₑ) := ENNReal.tsum_mul_right
    _ = ⨆ z : (Fin d → ℤ), ‖f z‖ₑ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (gResolventTensor_nonneg hr d)
          (summable_gResolventTensor d hr), tsum_gResolventTensor d hr, ENNReal.ofReal_one, one_mul]

theorem gResolventMaximal_iSup_le (d : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (⨆ x : (Fin d → ℤ), gResolventMaximal d f x) ≤ ⨆ x : (Fin d → ℤ), ‖f x‖ₑ :=
  le_trans (iSup_mono (gResolventMaximal_le_abs d f)) (gResolventMaximalAbs_iSup_eq d f).le

/-- Fiberwise maximal function `sup_{τ > 0} ‖T_{u, τ} f(x)‖ₑ` of a measurable family of operators
`T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ`. -/
noncomputable def semigroupMaximal (d : ℕ) {Ω : Type*}
    (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ)
    (u : Ω) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ENNReal :=
  ⨆ τ : ℝ, ⨆ _ : 0 < τ, ‖T u τ f x‖ₑ

/-- Pointwise Jensen / Hölder inequality on a probability space `(Ω, P)` for `1 < p < ∞`:
`(∫⁻ u, F u ∂P)^p ≤ ∫⁻ u, (F u)^p ∂P`. -/
theorem prob_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : ℝ} (hp : 1 < p) {F : Ω → ENNReal} (hF : AEMeasurable F P) :
    (∫⁻ u, F u ∂P) ^ p ≤ ∫⁻ u, (F u) ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  set q := p / (p - 1)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    simp only [q]
    field_simp [hp1]
    ring
  have hhold :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hF aemeasurable_const (g := fun _ => (1 : ENNReal))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
  have hle := ENNReal.rpow_le_rpow hhold hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hle
  exact hle

/-- Probability-Mixture Minkowski/Hölder Lift:
given a probability space `(Ω, P)` (`representing u ~ Exp(1)^{⊗d}`) and operators `T_{u, τ}` such
that `(G_τ^{⊗d} * f)(x) = ∫ u, T_{u, τ} f(x) ∂P` (`sup_τ` outside `∫_P`) and `P`-a.e. `u` satisfies
the CHMNW symmetric Markov semigroup maximal `ℓ^p(ℤ^d)` bound `≤ (p')^p`, Hölder + Tonelli yield
`∑' x, (G_*^{⊗d} f(x))^p ≤ (p')^p ∑' x, ‖f(x)‖ₑ^p`. -/
theorem gResolventMaximal_tsum_rpow_le_of_mixture {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ) {p : ℝ} (hp : 1 < p)
    (f : (Fin d → ℤ) → ℝ)
    (hmix : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin d → ℤ,
      gResolventConv d r f x = ∫ u, T u (tauOfR r) f x ∂P)
    (hmeas : ∀ x : Fin d → ℤ, AEMeasurable (fun u => semigroupMaximal d T u f x) P)
    (hchmnw : ∀ᵐ u ∂P,
      (∑' x : (Fin d → ℤ), (semigroupMaximal d T u f x) ^ p) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) :
    (∑' x : (Fin d → ℤ), (gResolventMaximal d f x) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ x : Fin d → ℤ,
      gResolventMaximal d f x ≤ ∫⁻ u, semigroupMaximal d T u f x ∂P := by
    intro x
    unfold gResolventMaximal
    refine iSup₂_le (fun r hr => ?_)
    rw [hmix r hr x]
    calc ‖∫ u, T u (tauOfR r) f x ∂P‖ₑ
        ≤ ∫⁻ u, ‖T u (tauOfR r) f x‖ₑ ∂P := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u, semigroupMaximal d T u f x ∂P := by
          refine lintegral_mono (fun u => ?_)
          exact le_iSup₂_of_le (tauOfR r) (tauOfR_pos hr) le_rfl
  calc ∑' x : (Fin d → ℤ), (gResolventMaximal d f x) ^ p
      ≤ ∑' x : (Fin d → ℤ), (∫⁻ u, semigroupMaximal d T u f x ∂P) ^ p := by
        refine tsum_le_tsum (fun x => ?_)
        exact ENNReal.rpow_le_rpow (hpt x) hp0.le
    _ ≤ ∑' x : (Fin d → ℤ), ∫⁻ u, (semigroupMaximal d T u f x) ^ p ∂P :=
        tsum_le_tsum (fun x => prob_lintegral_rpow_le P hp (hmeas x))
    _ = ∫⁻ u, (∑' x : (Fin d → ℤ), (semigroupMaximal d T u f x) ^ p) ∂P :=
        (lintegral_tsum (fun x => (hmeas x).pow_const p)).symm
    _ ≤ ∫⁻ _, ENNReal.ofReal ((p / (p - 1)) ^ p) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ∂P :=
        lintegral_mono_ae hchmnw
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p := by
        rw [lintegral_const, measure_univ, mul_one]

/-- `eLpNorm` formulation of the dimension-free `ℓ^p(ℤ^d)` bound `‖G_*^{⊗d} f‖_{ℓ^p} ≤ p' ‖f‖_{ℓ^p}`. -/
theorem gResolventMaximal_eLpNorm_le_of_mixture {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ) {p : ℝ} (hp : 1 < p)
    (f : (Fin d → ℤ) → ℝ)
    (hmix : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin d → ℤ,
      gResolventConv d r f x = ∫ u, T u (tauOfR r) f x ∂P)
    (hmeas : ∀ x : Fin d → ℤ, AEMeasurable (fun u => semigroupMaximal d T u f x) P)
    (hchmnw : ∀ᵐ u ∂P,
      (∑' x : (Fin d → ℤ), (semigroupMaximal d T u f x) ^ p) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) :
    eLpNorm (gResolventMaximal d f) (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) Measure.count := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr hp0 |>.ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
      (aestronglyMeasurable_ennreal_discrete _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
      (aestronglyMeasurable_real_discrete _),
    ENNReal.toReal_ofReal hp0.le, lintegral_count, lintegral_count]
  have henorm : ∀ a : ENNReal, ‖a‖ₑ = a := fun _ => rfl
  simp only [henorm]
  have htsum := gResolventMaximal_tsum_rpow_le_of_mixture P T hp f hmix hmeas hchmnw
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg hp0.le (by linarith)
  calc (∑' x : (Fin d → ℤ), (gResolventMaximal d f x) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htsum (by positivity)
    _ = (ENNReal.ofReal ((p / (p - 1)) ^ p)) ^ (1 / p) *
          (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (p / (p - 1)) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ^ (1 / p) := by
        congr 1
        rw [← ENNReal.ofReal_rpow_of_nonneg hq0 hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- When `f ∈ ℓ^p(ℤ^d)` (`0 < p < ∞`), `f` is bounded on `ℤ^d` and hence
`G_*^{⊗d} |f|(x) = G_*^{⊗d} (fun y => |f y|)(x)`. -/
theorem gResolventMaximalAbs_eq_gResolventMaximal_abs {d : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin d → ℤ) → ℝ} (hfin : (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) ≠ ⊤)
    (x : Fin d → ℤ) :
    gResolventMaximalAbs d f x = gResolventMaximal d (fun y => |f y|) x := by
  set B := ((∑' z : (Fin d → ℤ), ‖f z‖ₑ ^ p) ^ (1 / p)).toReal
  have htop : (∑' z : (Fin d → ℤ), ‖f z‖ₑ ^ p) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hbnd : ∀ z : (Fin d → ℤ), |f z| ≤ B := by
    intro z
    have hz : ‖f z‖ₑ ≤ (∑' w : (Fin d → ℤ), ‖f w‖ₑ ^ p) ^ (1 / p) := by
      have hle : ‖f z‖ₑ ^ p ≤ ∑' w : (Fin d → ℤ), ‖f w‖ₑ ^ p :=
        le_tsum (fun w : Fin d → ℤ => ‖f w‖ₑ ^ p) z
      have hrp := ENNReal.rpow_le_rpow hle (by positivity : 0 ≤ 1 / p)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hrp
      exact hrp
    rw [Real.eNorm_eq_ofReal_abs] at hz
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hz
  unfold gResolventMaximalAbs gResolventMaximal gResolventConv
  congr 1; ext r; congr 1; ext hr
  have hsum : Summable (fun y : (Fin d → ℤ) => gResolventTensor d r y * |f (x - y)|) := by
    refine Summable.of_nonneg_of_le
      (fun y => mul_nonneg (gResolventTensor_nonneg hr d y) (abs_nonneg _))
      (fun y => mul_le_mul_of_nonneg_left (hbnd (x - y)) (gResolventTensor_nonneg hr d y))
      ((summable_gResolventTensor d hr).mul_right B)
  have hnn : 0 ≤ ∑' y : (Fin d → ℤ), gResolventTensor d r y * |f (x - y)| :=
    tsum_nonneg (fun y => mul_nonneg (gResolventTensor_nonneg hr d y) (abs_nonneg _))
  rw [Real.eNorm_eq_ofReal hnn,
    ENNReal.ofReal_tsum_of_nonneg
      (fun y => mul_nonneg (gResolventTensor_nonneg hr d y) (abs_nonneg _)) hsum]
  refine tsum_congr (fun y => ?_)
  rw [ENNReal.ofReal_mul (gResolventTensor_nonneg hr d y), Real.eNorm_eq_ofReal_abs]

/-- Cross-polytope `ℓ^p(ℤ^d)` bound deduced from the probability-mixture `p'` bound and Delannoy
saddle domination:
`‖M_{*, E, B_1^d}^{ℤ^d} f‖_{ℓ^p(ℤ^d)} ≤ C_* √(min(d, max(1, R_max))) p' ‖f‖_{ℓ^p(ℤ^d)}`. -/
theorem crossPolytopeMaximalOn_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {C_star : ℝ}
    (hSaddle : DelannoySaddleBound C_star) {d : ℕ} (hd : 1 ≤ d)
    {E : Set ℝ} {R_max : ℝ} (hE : ∀ R ∈ E, R ≤ R_max)
    (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ) {p : ℝ} (hp : 1 < p)
    (f : (Fin d → ℤ) → ℝ)
    (hmix : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin d → ℤ,
      gResolventConv d r (fun y => |f y|) x = ∫ u, T u (tauOfR r) (fun y => |f y|) x ∂P)
    (hmeas : ∀ x : Fin d → ℤ,
      AEMeasurable (fun u => semigroupMaximal d T u (fun y => |f y|) x) P)
    (hchmnw : ∀ᵐ u ∂P,
      (∑' x : (Fin d → ℤ), (semigroupMaximal d T u (fun y => |f y|) x) ^ p) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) :
    eLpNorm (crossPolytopeMaximalOn d E f) (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) * (p / (p - 1))) *
        eLpNorm f (ENNReal.ofReal p) Measure.count := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr hp0 |>.ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK0 : 0 ≤ C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) :=
    mul_nonneg hSaddle.1.le (Real.sqrt_nonneg _)
  by_cases hfin : (∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) = ⊤
  · have hrhs_top : eLpNorm f (ENNReal.ofReal p) Measure.count = ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
          (aestronglyMeasurable_real_discrete _),
        ENNReal.toReal_ofReal hp0.le, lintegral_count, hfin,
        ENNReal.top_rpow_of_pos (by positivity)]
    have hcoef_pos : 0 < C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) * (p / (p - 1)) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hmin1 : (0 : ℝ) < min (d : ℝ) (max 1 R_max) :=
        lt_of_lt_of_le zero_lt_one (le_min hd1 (le_max_left 1 R_max))
      have hC := hSaddle.1
      have hsqrt_pos : 0 < Real.sqrt (min (d : ℝ) (max 1 R_max)) := Real.sqrt_pos.mpr hmin1
      have hqp : 0 < p / (p - 1) := div_pos hp0 (by linarith)
      positivity
    rw [hrhs_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef_pos).ne']
    exact le_top
  · have habs_norm : ∀ y : (Fin d → ℤ), ‖|f y|‖ₑ = ‖f y‖ₑ := fun y => by
      simp [Real.eNorm_eq_ofReal_abs]
    have hchmnw' : ∀ᵐ u ∂P,
        (∑' x : (Fin d → ℤ), (semigroupMaximal d T u (fun y => |f y|) x) ^ p) ≤
          ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖|f x|‖ₑ ^ p := by
      simpa [habs_norm] using hchmnw
    have hg := gResolventMaximal_eLpNorm_le_of_mixture P T hp (fun y => |f y|) hmix hmeas hchmnw'
    have heq_abs : gResolventMaximalAbs d f = gResolventMaximal d (fun y => |f y|) :=
      funext (gResolventMaximalAbs_eq_gResolventMaximal_abs hp0 hfin)
    have hnorm_f :
        eLpNorm (fun y => |f y|) (ENNReal.ofReal p) Measure.count =
          eLpNorm f (ENNReal.ofReal p) Measure.count := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
          (aestronglyMeasurable_real_discrete _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
          (aestronglyMeasurable_real_discrete _)]
      simp_rw [habs_norm]
    have hdom :
        eLpNorm (crossPolytopeMaximalOn d E f) (ENNReal.ofReal p) Measure.count ≤
          ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max))) *
            eLpNorm (gResolventMaximalAbs d f) (ENNReal.ofReal p) Measure.count := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
          (aestronglyMeasurable_ennreal_discrete _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
          (aestronglyMeasurable_ennreal_discrete _),
        ENNReal.toReal_ofReal hp0.le, lintegral_count, lintegral_count]
      have henorm : ∀ a : ENNReal, ‖a‖ₑ = a := fun _ => rfl
      simp only [henorm]
      set K := ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)))
      have hts :
          (∑' x : (Fin d → ℤ), (crossPolytopeMaximalOn d E f x) ^ p) ≤
            K ^ p * ∑' x : (Fin d → ℤ), (gResolventMaximalAbs d f x) ^ p := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum (fun x => ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        exact ENNReal.rpow_le_rpow
          (crossPolytopeMaximalOn_le_gResolventMaximalAbs hSaddle hd hE f x) hp0.le
      calc (∑' x : (Fin d → ℤ), (crossPolytopeMaximalOn d E f x) ^ p) ^ (1 / p)
          ≤ (K ^ p * ∑' x : (Fin d → ℤ), (gResolventMaximalAbs d f x) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hts (by positivity)
        _ = (K ^ p) ^ (1 / p) * (∑' x : (Fin d → ℤ), (gResolventMaximalAbs d f x) ^ p) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = K * (∑' x : (Fin d → ℤ), (gResolventMaximalAbs d f x) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [ENNReal.ofReal_mul hK0, mul_assoc, ← hnorm_f]
    rw [← heq_abs] at hg
    exact le_trans hdom (mul_le_mul' le_rfl hg)

/-! ### 3.2. Small-Scale `2^m` Delannoy Buckets, Macroscopic Unit-Cube Transference, & `d`-Lacunarity -/

private lemma ennreal_tsum_finsetSum {ι α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ι → ENNReal) :
    (∑' x : ι, ∑ a ∈ s, g a x) = ∑ a ∈ s, ∑' x : ι, g a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-- Exact `ℓ¹(ℤ^d)` norm conservation for single-scale cross-polytope averages:
`∑' x, A_R f(x) = ∑' x, ‖f(x)‖ₑ`. -/
theorem tsum_crossPolytopeAvg (d R : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ), ENNReal.ofReal (crossPolytopeAvg d R f x)) =
      ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  have hdpos : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
  have hpoint : ∀ x : (Fin d → ℤ),
      ENNReal.ofReal (crossPolytopeAvg d R f x) =
        ENNReal.ofReal (1 / (delannoy d R : ℝ)) *
          ∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ := by
    intro x
    unfold crossPolytopeAvg
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
  simp_rw [hpoint]
  rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
  have hshift : ∀ y : (Fin d → ℤ), (∑' x : (Fin d → ℤ), ‖f (x - y)‖ₑ) = ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
    fun y => (Equiv.subRight y).tsum_eq (fun z => ‖f z‖ₑ)
  simp_rw [hshift]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hcard : ((crossPolytope d R).card : ENNReal) = ENNReal.ofReal (delannoy d R : ℝ) := by
    rw [ENNReal.ofReal_natCast]
    rfl
  rw [hcard, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hdpos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Active dyadic-cardinality bucket indices `{⌊log_2 D(d, R)⌋ : 0 ≤ R ≤ d²}`. -/
def activeBuckets (d : ℕ) : Finset ℕ :=
  (Finset.Iic (d ^ 2)).image (fun R => Nat.log 2 (delannoy d R))

/-- Number of nonempty dyadic Delannoy cardinality buckets on `0 ≤ R ≤ d²`. -/
def bucketCount (d : ℕ) : ℕ :=
  (activeBuckets d).card

/-- Stirling-type upper bound `D(d, d²) ≤ (e (2d + 1))^d` from `delannoy_upper_volume_nat` and `d^d / d! ≤ e^d`. -/
theorem delannoy_sq_le_exp_mul {d : ℕ} (hd : 1 ≤ d) :
    (delannoy d (d ^ 2) : ℝ) ≤ (Real.exp 1 * (2 * (d : ℝ) + 1)) ^ d := by
  have _ := hd
  have hup := delannoy_upper_volume_nat d (d ^ 2)
  have hstirling : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1) ^ d := by
    have hterm : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), (d : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (d : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
    have hpow : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have hrew : (2 * ((d ^ 2 : ℕ) : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) =
      ((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * (d : ℝ) + 1) ^ d := by
    push_cast
    have hmul : 2 * (d : ℝ) ^ 2 + (d : ℝ) = (d : ℝ) * (2 * (d : ℝ) + 1) := by ring
    rw [hmul, mul_pow, mul_div_right_comm]
  calc (delannoy d (d ^ 2) : ℝ)
      ≤ (2 * ((d ^ 2 : ℕ) : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) := hup
    _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * (2 * (d : ℝ) + 1) ^ d := hrew
    _ ≤ (Real.exp 1) ^ d * (2 * (d : ℝ) + 1) ^ d := by gcongr
    _ = (Real.exp 1 * (2 * (d : ℝ) + 1)) ^ d := (mul_pow _ _ _).symm

/-- Explicit `O(d log(1 + d))` cap on `bucketCount d`:
`bucketCount d ≤ ⌊d log(e(2d + 1)) / log 2⌋₊ + 1 ≤ 10 d log(1 + d)` for all `d ≥ 1`. -/
theorem bucketCount_le {d : ℕ} (hd : 1 ≤ d) :
    bucketCount d ≤
      ⌊(d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2⌋₊ + 1 := by
  set M := ⌊(d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2⌋₊
  have hsub : activeBuckets d ⊆ Finset.Iic M := by
    intro m hm
    simp only [activeBuckets, Finset.mem_image, Finset.mem_Iic] at hm ⊢
    rcases hm with ⟨R, hR, rfl⟩
    set k := Nat.log 2 (delannoy d R)
    have hk_pow : 2 ^ k ≤ delannoy d R :=
      Nat.pow_log_le_self 2 (delannoy_pos d R).ne'
    have hR_le : delannoy d R ≤ delannoy d (d ^ 2) := delannoy_mono_right d hR
    have hpow_real : (2 : ℝ) ^ k ≤ (Real.exp 1 * (2 * (d : ℝ) + 1)) ^ d := by
      have h1 : (2 : ℝ) ^ k ≤ (delannoy d (d ^ 2) : ℝ) := by exact_mod_cast le_trans hk_pow hR_le
      exact le_trans h1 (delannoy_sq_le_exp_mul hd)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : (k : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) := by
      have hl := Real.log_le_log (by positivity) hpow_real
      simpa [Real.log_pow] using hl
    have hk_div : (k : ℝ) ≤ (d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_le
    exact Nat.le_floor hk_div
  calc bucketCount d = (activeBuckets d).card := rfl
    _ ≤ (Finset.Iic M).card := Finset.card_le_card hsub
    _ = M + 1 := Nat.card_Iic M

theorem bucketCount_le_ten_mul_dim_log {d : ℕ} (hd : 1 ≤ d) :
    (bucketCount d : ℝ) ≤ 10 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1d : (2 : ℝ) ≤ 1 + (d : ℝ) := by linarith
  have hexp_half_lt2 : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hneg := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    rw [Real.exp_neg] at hneg
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hneg hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp_lt4 : Real.exp 1 < 4 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hexp_half_lt2 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hsq
    have hmul : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [hmul] at hsq
    norm_num at hsq
    exact hsq
  have hhalf_lt_log2 : (1 : ℝ) / 2 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_half_lt2
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog1d_ge : Real.log 2 ≤ Real.log (1 + (d : ℝ)) :=
    Real.log_le_log (by norm_num) h1d
  have hbase_le : Real.exp 1 * (2 * (d : ℝ) + 1) ≤ (1 + (d : ℝ)) ^ 4 := by
    set t := 1 + (d : ℝ)
    have ht2 : 2 ≤ t := h1d
    have ht3 : 8 ≤ t ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht2 3
    have h2d1 : 2 * (d : ℝ) + 1 ≤ 2 * t := by simp only [t]; linarith
    calc Real.exp 1 * (2 * (d : ℝ) + 1)
        ≤ 4 * (2 * t) := mul_le_mul hexp_lt4.le h2d1 (by positivity) (by norm_num)
      _ = 8 * t := by ring
      _ ≤ t ^ 3 * t := mul_le_mul_of_nonneg_right ht3 (by linarith)
      _ = t ^ 4 := by ring
  have hlog_le : Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) ≤ 4 * Real.log (1 + (d : ℝ)) := by
    have hl := Real.log_le_log (by positivity) hbase_le
    simpa [Real.log_pow] using hl
  have hdiv_le :
      (d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2 ≤
        8 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    rw [div_le_iff₀ hlog2_pos]
    have h1 : (d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) ≤
        4 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by nlinarith
    have h2 : 1 ≤ 2 * Real.log 2 := by linarith
    have hnn : 0 ≤ 4 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
      have : 0 < Real.log (1 + (d : ℝ)) := lt_of_lt_of_le hlog2_pos hlog1d_ge
      positivity
    nlinarith
  have hone_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log (1 + (d : ℝ)) := by
    have : (1 : ℝ) / 2 < Real.log (1 + (d : ℝ)) := lt_of_lt_of_le hhalf_lt_log2 hlog1d_ge
    nlinarith
  have hbc : (bucketCount d : ℝ) ≤
      (⌊(d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast bucketCount_le hd
  have hfl :
      (⌊(d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2⌋₊ : ℝ) ≤
        (d : ℝ) * Real.log (Real.exp 1 * (2 * (d : ℝ) + 1)) / Real.log 2 := by
    have hpos_num : 1 ≤ Real.exp 1 * (2 * (d : ℝ) + 1) := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith
    exact Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hpos_num)) hlog2_pos.le)
  linarith

/-- Unconditional small-radius (`0 ≤ R ≤ d²`) Delannoy `2^m`-bucket strong `(ℓ¹, ℓ¹)` bound:
`∑' x, (⨆ R ≤ d², A_R f(x)) ≤ 2 * bucketCount d * ∑' x, ‖f(x)‖ₑ`. -/
theorem tsum_small_radii_le_bucketCount (d : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ),
        (⨆ R : ℕ, ⨆ _ : R ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d R f x))) ≤
      2 * (bucketCount d : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  let fiber : ℕ → Finset ℕ := fun m =>
    (Finset.Iic (d ^ 2)).filter (fun R => Nat.log 2 (delannoy d R) = m)
  have hne : ∀ m ∈ activeBuckets d, (fiber m).Nonempty := by
    intro m hm
    simp only [activeBuckets, Finset.mem_image] at hm
    rcases hm with ⟨R, hR, rfl⟩
    exact ⟨R, Finset.mem_filter.mpr ⟨hR, rfl⟩⟩
  obtain ⟨Rstar, hRstar⟩ :
      ∃ Rstar : ℕ → ℕ, ∀ m ∈ activeBuckets d, Rstar m ∈ fiber m ∧ ∀ r ∈ fiber m, r ≤ Rstar m := by
    refine ⟨fun m => if hm : m ∈ activeBuckets d then (fiber m).max' (hne m hm) else 0, ?_⟩
    intro m hm
    simp only [hm, ↓reduceDIte]
    exact ⟨Finset.max'_mem (fiber m) (hne m hm), fun r hr => Finset.le_max' (fiber m) r hr⟩
  have hpt : ∀ x : (Fin d → ℤ),
      (⨆ R : ℕ, ⨆ _ : R ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d R f x)) ≤
        ∑ m ∈ activeBuckets d,
          2 * ENNReal.ofReal (crossPolytopeAvg d (Rstar m) f x) := by
    intro x
    refine iSup₂_le (fun R hR => ?_)
    set m := Nat.log 2 (delannoy d R)
    have hm : m ∈ activeBuckets d :=
      Finset.mem_image.mpr ⟨R, Finset.mem_Iic.mpr hR, rfl⟩
    have hR_fib : R ∈ fiber m := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hR, rfl⟩
    have hRs_mem : Rstar m ∈ fiber m := (hRstar m hm).1
    have hR_le_Rs : R ≤ Rstar m := (hRstar m hm).2 R hR_fib
    have hlog_Rs : Nat.log 2 (delannoy d (Rstar m)) = m := (Finset.mem_filter.mp hRs_mem).2
    have hpow_R : 2 ^ m ≤ delannoy d R := Nat.pow_log_le_self 2 (delannoy_pos d R).ne'
    have hpow_Rs : delannoy d (Rstar m) < 2 ^ (m + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (delannoy d (Rstar m))
      rwa [Nat.succ_eq_add_one, hlog_Rs] at hlt
    have hcard_lt : (delannoy d (Rstar m) : ℝ) ≤ 2 * (delannoy d R : ℝ) := by
      have hnat : delannoy d (Rstar m) ≤ 2 * delannoy d R := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      exact_mod_cast hnat
    have hsum_le :
        (∑ y ∈ crossPolytope d R, |f (x - y)|) ≤
          ∑ y ∈ crossPolytope d (Rstar m), |f (x - y)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (crossPolytope_mono hR_le_Rs) (fun _ _ _ => abs_nonneg _)
    have havg_le : crossPolytopeAvg d R f x ≤ 2 * crossPolytopeAvg d (Rstar m) f x := by
      unfold crossPolytopeAvg
      have hdR : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
      have hdRs : (0 : ℝ) < delannoy d (Rstar m) := by exact_mod_cast delannoy_pos d (Rstar m)
      have hinv : 1 / (delannoy d R : ℝ) ≤ 2 * (1 / (delannoy d (Rstar m) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hcard_lt
          (inv_nonneg.mpr (mul_nonneg hdR.le hdRs.le))
        have hl : (delannoy d (Rstar m) : ℝ) *
            ((delannoy d R : ℝ) * (delannoy d (Rstar m) : ℝ))⁻¹ =
            1 / (delannoy d R : ℝ) := by field_simp [hdR.ne', hdRs.ne']
        have hr : 2 * (delannoy d R : ℝ) *
            ((delannoy d R : ℝ) * (delannoy d (Rstar m) : ℝ))⁻¹ =
            2 * (1 / (delannoy d (Rstar m) : ℝ)) := by field_simp [hdR.ne', hdRs.ne']
        linarith
      calc (1 / (delannoy d R : ℝ)) * ∑ y ∈ crossPolytope d R, |f (x - y)|
          ≤ (2 * (1 / (delannoy d (Rstar m) : ℝ))) *
              ∑ y ∈ crossPolytope d (Rstar m), |f (x - y)| :=
            mul_le_mul hinv hsum_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
        _ = 2 * ((1 / (delannoy d (Rstar m) : ℝ)) *
              ∑ y ∈ crossPolytope d (Rstar m), |f (x - y)|) := by ring
    have henn_le :
        ENNReal.ofReal (crossPolytopeAvg d R f x) ≤
          2 * ENNReal.ofReal (crossPolytopeAvg d (Rstar m) f x) := by
      calc ENNReal.ofReal (crossPolytopeAvg d R f x)
          ≤ ENNReal.ofReal (2 * crossPolytopeAvg d (Rstar m) f x) := ENNReal.ofReal_le_ofReal havg_le
        _ = 2 * ENNReal.ofReal (crossPolytopeAvg d (Rstar m) f x) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact le_trans henn_le
      (Finset.single_le_sum
        (f := fun k : ℕ => 2 * ENNReal.ofReal (crossPolytopeAvg d (Rstar k) f x))
        (fun _ _ => bot_le) hm)
  calc ∑' x : (Fin d → ℤ),
        (⨆ R : ℕ, ⨆ _ : R ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d R f x))
      ≤ ∑' x : (Fin d → ℤ),
          ∑ m ∈ activeBuckets d,
            2 * ENNReal.ofReal (crossPolytopeAvg d (Rstar m) f x) :=
        tsum_le_tsum hpt
    _ = ∑ m ∈ activeBuckets d,
          2 * ∑' x : (Fin d → ℤ), ENNReal.ofReal (crossPolytopeAvg d (Rstar m) f x) := by
        rw [ennreal_tsum_finsetSum]
        refine Finset.sum_congr rfl (fun m _ => ENNReal.tsum_mul_left)
    _ = ∑ _ ∈ activeBuckets d, 2 * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [tsum_crossPolytopeAvg]
    _ = 2 * (bucketCount d : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hbc : ((activeBuckets d).card : ENNReal) = (bucketCount d : ENNReal) := rfl
        rw [hbc, ← mul_assoc, mul_comm (bucketCount d : ENNReal) 2]

/-- Unconditional small dyadic-radius (`2^m ≤ d²`) strong `(ℓ¹, ℓ¹)` bound:
`∑' x, (⨆_{2^m ≤ d²} A_{2^m} f(x)) ≤ (2 log_2 d + 1) ∑' x, ‖f(x)‖ₑ`. -/
theorem tsum_small_dyadic_le {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ) :
    (∑' x : (Fin d → ℤ),
        (⨆ m : ℕ, ⨆ _ : 2 ^ m ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x))) ≤
      ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  set M := ⌊2 * Real.log (d : ℝ) / Real.log 2⌋₊
  have hmem : ∀ m : ℕ, 2 ^ m ≤ d ^ 2 → m ∈ Finset.Iic M := by
    intro m hm
    rw [Finset.mem_Iic]
    have hpow : (2 : ℝ) ^ m ≤ ((d : ℝ)) ^ 2 := by exact_mod_cast hm
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl := Real.log_le_log (by positivity) hpow
    simp only [Real.log_pow, Nat.cast_ofNat] at hl
    exact Nat.le_floor ((le_div_iff₀ hlog2).mpr hl)
  have hpt : ∀ x : (Fin d → ℤ),
      (⨆ m : ℕ, ⨆ _ : 2 ^ m ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)) ≤
        ∑ m ∈ Finset.Iic M, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x) := by
    intro x
    refine iSup₂_le (fun m hm => ?_)
    exact Finset.single_le_sum
      (f := fun k : ℕ => ENNReal.ofReal (crossPolytopeAvg d (2 ^ k) f x))
      (fun _ _ => bot_le) (hmem m hm)
  have hM_le : ((M + 1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfl : (M : ℝ) ≤ 2 * Real.log (d : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hd1)) hlog2.le)
    linarith
  calc ∑' x : (Fin d → ℤ),
        (⨆ m : ℕ, ⨆ _ : 2 ^ m ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x))
      ≤ ∑' x : (Fin d → ℤ), ∑ m ∈ Finset.Iic M, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x) :=
        tsum_le_tsum hpt
    _ = ∑ m ∈ Finset.Iic M, ∑' x : (Fin d → ℤ), ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x) :=
        ennreal_tsum_finsetSum _ _
    _ = ∑ _ ∈ Finset.Iic M, ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        refine Finset.sum_congr rfl (fun m _ => tsum_crossPolytopeAvg d (2 ^ m) f)
    _ = ((M + 1 : ℕ) : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        rw [Finset.sum_const, Nat.card_Iic M, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
        mul_le_mul' hM_le le_rfl

/-- Macroscopic triangle-inequality cube inclusion:
if `u ∈ Q_x`, `w ∈ Q_y`, and `x - y ∈ B_1^d(R)`, then `∑_j |u_j - w_j| ≤ R + d`
(`w ∈ B_1^d(u, R + d)`). -/
theorem unitCube_sub_mem_l1Ball_add_dim {d R : ℕ} {x y : Fin d → ℤ} {u w : Fin d → ℝ}
    (hu : u ∈ unitCube d x) (hw : w ∈ unitCube d y) (hxy : x - y ∈ crossPolytope d R) :
    (∑ j : Fin d, |u j - w j|) ≤ (R : ℝ) + (d : ℝ) := by
  rw [mem_crossPolytope_iff] at hxy
  simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico] at hu hw
  have hj : ∀ j : Fin d, |u j - w j| ≤ ((x j - y j).natAbs : ℝ) + 1 := by
    intro j
    have hu_j : |u j - (x j : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩
    have hw_j : |(y j : ℝ) - w j| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [(hw j).2], by linarith [(hw j).1]⟩
    have hxy_j : |(x j : ℝ) - (y j : ℝ)| = ((x j - y j).natAbs : ℝ) := by
      have : (x j : ℝ) - (y j : ℝ) = ((x j - y j : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      simp
    calc |u j - w j|
        = |(u j - (x j : ℝ)) + ((x j : ℝ) - (y j : ℝ)) + ((y j : ℝ) - w j)| := by ring_nf
      _ ≤ |(u j - (x j : ℝ)) + ((x j : ℝ) - (y j : ℝ))| + |(y j : ℝ) - w j| := abs_add_le _ _
      _ ≤ |u j - (x j : ℝ)| + |(x j : ℝ) - (y j : ℝ)| + |(y j : ℝ) - w j| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ ((x j - y j).natAbs : ℝ) + 1 := by linarith
  calc ∑ j : Fin d, |u j - w j|
      ≤ ∑ j : Fin d, (((x j - y j).natAbs : ℝ) + 1) := Finset.sum_le_sum (fun j _ => hj j)
    _ = (∑ j : Fin d, ((x j - y j).natAbs : ℝ)) + (d : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
    _ ≤ (R : ℝ) + (d : ℝ) := by
        have hxy_r : (∑ j : Fin d, ((x j - y j).natAbs : ℝ)) ≤ (R : ℝ) := by exact_mod_cast hxy
        linarith

/-- Macroscopic continuous-to-discrete volume ratio:
for `d ≥ 1` and `R ≥ d²`,
`((2(R + d))^d / d!) / ((2 R)^d / d!) = (1 + d / R)^d < e`. -/
theorem macroscopic_volume_ratio_lt_exp {d R : ℕ} (hd : 1 ≤ d) (hR : d ^ 2 ≤ R) :
    ((2 * ((R : ℝ) + (d : ℝ))) ^ d / (d.factorial : ℝ)) /
        ((2 * (R : ℝ)) ^ d / (d.factorial : ℝ)) =
      (1 + (d : ℝ) / (R : ℝ)) ^ d ∧
      (1 + (d : ℝ) / (R : ℝ)) ^ d < Real.exp 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR_pos_nat : 0 < R := lt_of_lt_of_le (pow_pos hd 2) hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR_pos_nat
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_div_div_cancel_right₀ hfac, ← div_pow]
    congr 1
    field_simp [hR0.ne']
  · have hR_ge : (d : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hR
    have hdiv_le : (d : ℝ) / (R : ℝ) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ hR0 hd0]
      nlinarith
    have hlt_exp : 1 + 1 / (d : ℝ) < Real.exp (1 / (d : ℝ)) := by
      have h := Real.add_one_lt_exp (by positivity : (1 / (d : ℝ)) ≠ 0)
      linarith
    calc (1 + (d : ℝ) / (R : ℝ)) ^ d
        ≤ (1 + 1 / (d : ℝ)) ^ d := by gcongr
      _ < (Real.exp (1 / (d : ℝ))) ^ d :=
          pow_lt_pow_left₀ hlt_exp (by positivity) (by omega)
      _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp 1 := by
          congr 1
          field_simp [hd0.ne']

/-- Strict `d`-lacunarity of shifted dyadic radii `s_m = 2^m + d` within modulo-`L` congruence
classes: for `d ≥ 1`, `m + L ≤ m'`, `d + 1 ≤ 2^L`, and `d² ≤ 2^m`
(`in particular when d² < 2^m`), `(2^{m'} + d) / (2^m + d) > d`. -/
theorem dyadic_shifted_radius_lacunary {d m m' L : ℕ} (hd : 1 ≤ d) (hmm' : m + L ≤ m')
    (hL : (d : ℝ) + 1 ≤ (2 : ℝ) ^ L) (hm : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ m) :
    (d : ℝ) < ((2 : ℝ) ^ m' + (d : ℝ)) / ((2 : ℝ) ^ m + (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (2 : ℝ) ^ m + (d : ℝ) := by positivity
  rw [lt_div_iff₀ hden]
  have hpow : ((d : ℝ) + 1) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m' := by
    calc ((d : ℝ) + 1) * (2 : ℝ) ^ m
        ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ m := by gcongr
      _ = (2 : ℝ) ^ (L + m) := (pow_add 2 L m).symm
      _ ≤ (2 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

/-- Piecewise-constant unit-cube step-function embedding `f̃(u) = |f(⌊u + 1/2⌋)|` on `ℝ^d`. -/
noncomputable def stepEmbed (d : ℕ) (f : (Fin d → ℤ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  |f (fun j => ⌊u j + 1 / 2⌋)|

theorem measurable_stepEmbed (d : ℕ) (f : (Fin d → ℤ) → ℝ) : Measurable (stepEmbed d f) := by
  have hfl : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' (fun k => ?_)
    have hset : (Int.floor ⁻¹' ({k} : Set ℤ)) = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext t
      simp
    rw [hset]
    exact measurableSet_Ico
  have hcoord : Measurable (fun u : Fin d → ℝ => fun j : Fin d => ⌊u j + 1 / 2⌋) :=
    measurable_pi_iff.mpr (fun j => hfl.comp ((continuous_apply j).add continuous_const).measurable)
  exact (measurable_of_countable (fun y : Fin d → ℤ => |f y|)).comp hcoord

/-- Exact `L¹(ℝ^d) = ℓ¹(ℤ^d)` norm preservation of `stepEmbed`. -/
theorem lintegral_stepEmbed_eq_tsum (d : ℕ) (f : (Fin d → ℤ) → ℝ) :
    (∫⁻ w : (Fin d → ℝ), ‖stepEmbed d f w‖ₑ) = ∑' y : (Fin d → ℤ), ‖f y‖ₑ := by
  have huniv : (⋃ y : (Fin d → ℤ), unitCube d y) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun j => ⌊w j + 1 / 2⌋, mem_unitCube_iff_floor.mpr (fun _ => rfl)⟩
  calc ∫⁻ w : (Fin d → ℝ), ‖stepEmbed d f w‖ₑ
      = ∫⁻ w in (⋃ y : (Fin d → ℤ), unitCube d y), ‖stepEmbed d f w‖ₑ := by
        rw [huniv, Measure.restrict_univ]
    _ = ∑' y : (Fin d → ℤ), ∫⁻ w in unitCube d y, ‖stepEmbed d f w‖ₑ :=
        lintegral_iUnion (measurableSet_unitCube d) (pairwise_disjoint_unitCube d) _
    _ = ∑' y : (Fin d → ℤ), ‖f y‖ₑ := by
        refine tsum_congr (fun y => ?_)
        have hcongr :
            ∫⁻ w in unitCube d y, ‖stepEmbed d f w‖ₑ = ∫⁻ _ in unitCube d y, ‖f y‖ₑ := by
          refine setLIntegral_congr_fun (measurableSet_unitCube d y) (fun w hw => ?_)
          have hwy : (fun j : Fin d => ⌊w j + 1 / 2⌋) = y := funext (mem_unitCube_iff_floor.mp hw)
          dsimp only [stepEmbed]
          rw [hwy, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
        rw [hcongr, setLIntegral_const, volume_unitCube, mul_one]

/-- Pointwise macroscopic unit-cube transference:
for every `d ≥ 1`, `R ≥ d²`, `x ∈ ℤ^d`, and `u ∈ Q_x`,
`A_R f(x) ≤ e * Vol(B_1^d(u, R + d))⁻¹ ∫_{B_1^d(u, R + d)} f̃(w) dw`. -/
theorem crossPolytopeAvg_le_exp_mul_contAvg {d R : ℕ} (hd : 1 ≤ d) (hR : d ^ 2 ≤ R)
    (f : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} {u : Fin d → ℝ} (hu : u ∈ unitCube d x) :
    ENNReal.ofReal (crossPolytopeAvg d R f x) ≤
      ENNReal.ofReal (Real.exp 1) *
        ((volume (l1Ball d u ((R : ℝ) + (d : ℝ))))⁻¹ *
          ∫⁻ w in l1Ball d u ((R : ℝ) + (d : ℝ)), ‖stepEmbed d f w‖ₑ) := by
  let S : Finset (Fin d → ℤ) := (crossPolytope d R).map ⟨fun y => x - y, sub_right_injective⟩
  have hsub : (⋃ z ∈ S, unitCube d z) ⊆ l1Ball d u ((R : ℝ) + (d : ℝ)) := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop, S, Finset.mem_map, Function.Embedding.coeFn_mk] at hw
    rcases hw with ⟨z, ⟨y, hy, rfl⟩, hwz⟩
    have hxy : x - (x - y) ∈ crossPolytope d R := by simpa using hy
    change (∑ j : Fin d, |w j - u j|) ≤ (R : ℝ) + (d : ℝ)
    simp_rw [abs_sub_comm (w _) (u _)]
    exact unitCube_sub_mem_l1Ball_add_dim hu hwz hxy
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℤ)) (unitCube d) :=
    (pairwise_disjoint_unitCube d).set_pairwise _
  have hsum_int :
      (∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ) ≤
        ∫⁻ w in l1Ball d u ((R : ℝ) + (d : ℝ)), ‖stepEmbed d f w‖ₑ := by
    have hlhs :
        (∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ) =
          ∑ z ∈ S, ∫⁻ w in unitCube d z, ‖stepEmbed d f w‖ₑ := by
      simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hcongr :
          ∫⁻ w in unitCube d (x - y), ‖stepEmbed d f w‖ₑ = ∫⁻ _ in unitCube d (x - y), ‖f (x - y)‖ₑ := by
        refine setLIntegral_congr_fun (measurableSet_unitCube d (x - y)) (fun w hw => ?_)
        have hwy : (fun j : Fin d => ⌊w j + 1 / 2⌋) = x - y :=
          funext (mem_unitCube_iff_floor.mp hw)
        dsimp only [stepEmbed]
        rw [hwy, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [hcongr, setLIntegral_const, volume_unitCube, mul_one]
    rw [hlhs, ← lintegral_biUnion_finset hdisj (fun z _ => measurableSet_unitCube d z)]
    exact lintegral_mono_set hsub
  have hdpos : (0 : ℝ) < delannoy d R := by exact_mod_cast delannoy_pos d R
  have hR_pos_nat : 0 < R := lt_of_lt_of_le (pow_pos hd 2) hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR_pos_nat
  have hvol_pos : 0 < (2 * ((R : ℝ) + (d : ℝ))) ^ d / (d.factorial : ℝ) := by positivity
  have hvol_ratio :
      ((2 * ((R : ℝ) + (d : ℝ))) ^ d / (d.factorial : ℝ)) / (delannoy d R : ℝ) ≤ Real.exp 1 := by
    have hlow := delannoy_lower_volume_nat hd R
    have hlow_pos : 0 < (2 * (R : ℝ)) ^ d / (d.factorial : ℝ) := by positivity
    have hrat := macroscopic_volume_ratio_lt_exp hd hR
    calc ((2 * ((R : ℝ) + (d : ℝ))) ^ d / (d.factorial : ℝ)) / (delannoy d R : ℝ)
        ≤ ((2 * ((R : ℝ) + (d : ℝ))) ^ d / (d.factorial : ℝ)) /
            ((2 * (R : ℝ)) ^ d / (d.factorial : ℝ)) :=
          div_le_div_of_nonneg_left hvol_pos.le hlow_pos hlow
      _ ≤ Real.exp 1 := by rw [hrat.1]; exact hrat.2.le
  have hcoef :
      ENNReal.ofReal (1 / (delannoy d R : ℝ)) ≤
        ENNReal.ofReal (Real.exp 1) * (volume (l1Ball d u ((R : ℝ) + (d : ℝ))))⁻¹ := by
    rw [volume_l1Ball d u (by positivity), ← ENNReal.ofReal_inv_of_pos hvol_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, le_mul_inv_iff₀ hvol_pos, inv_mul_eq_div]
    exact hvol_ratio
  have havg :
      ENNReal.ofReal (crossPolytopeAvg d R f x) =
        ENNReal.ofReal (1 / (delannoy d R : ℝ)) * ∑ y ∈ crossPolytope d R, ‖f (x - y)‖ₑ := by
    unfold crossPolytopeAvg
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
  rw [havg, ← mul_assoc]
  exact mul_le_mul' hcoef hsum_int

/-- Continuous centered `ℓ₁^d`-ball maximal operator over a radius set `S ⊆ (0, ∞)` on `ℝ^d`. -/
noncomputable def contL1MaximalOn (d : ℕ) (S : Set ℝ) (g : (Fin d → ℝ) → ℝ)
    (u : Fin d → ℝ) : ENNReal :=
  ⨆ r : ℝ, ⨆ _ : r ∈ S, ⨆ _ : 0 < r, (volume (l1Ball d u r))⁻¹ * ∫⁻ w in l1Ball d u r, ‖g w‖ₑ

/-- Continuous full-radius centered `ℓ₁^d`-ball maximal operator on `ℝ^d`. -/
noncomputable def contL1Maximal (d : ℕ) (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ENNReal :=
  contL1MaximalOn d (Set.Ioi 0) g u

/-- Explicit continuous `ℝ^d` `ℓ₁^d`-ball weak-`(1, 1)` hypothesis (Stein–Strömberg 1983, Theorem 1, p. 260; Aldaz 2017, Theorem 5.2, p. 1752, giving `C_cont = C_SS * d * log(1 + d)`). -/
def ContinuousL1BallWeakBound (d : ℕ) (C_cont : ℝ) : Prop :=
  0 ≤ C_cont ∧ ∀ g : (Fin d → ℝ) → ℝ, Measurable g →
    HasWeakOneOneBound volume (contL1Maximal d g) (∫⁻ w, ‖g w‖ₑ) C_cont

/-- Explicit continuous `ℝ^d` `d`-lacunary `ℓ₁^d`-ball weak-`(1, 1)` hypothesis (Aldaz 2017,
Theorem 5.1, p. 1751, giving `C_lac = (e^{1/d} + 1)(1 + 2 e^{1/d}) < 12` for all `d ≥ 2`). -/
def ContinuousLacunaryL1WeakBound (d : ℕ) (C_lac : ℝ) : Prop :=
  0 ≤ C_lac ∧ ∀ (S : Set ℝ), (∀ r ∈ S, 0 < r) →
    (∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ < r₂ → (d : ℝ) * r₁ ≤ r₂) →
    ∀ g : (Fin d → ℝ) → ℝ, Measurable g →
      HasWeakOneOneBound volume (contL1MaximalOn d S g) (∫⁻ w, ‖g w‖ₑ) C_lac

private lemma count_weak_of_tsum {d : ℕ} (G : (Fin d → ℤ) → ENNReal) {lam : ℝ} :
    ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < G x} ≤
      ∑' x : (Fin d → ℤ), G x := by
  let A := {x : Fin d → ℤ | ENNReal.ofReal lam < G x}
  calc ENNReal.ofReal lam * Measure.count A
      = ∫⁻ _ in A, ENNReal.ofReal lam ∂Measure.count := (setLIntegral_const A _).symm
    _ ≤ ∫⁻ x in A, G x ∂Measure.count :=
        setLIntegral_mono' MeasurableSet.of_discrete (fun x hx => hx.le)
    _ ≤ ∫⁻ x, G x ∂Measure.count := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∑' x : (Fin d → ℤ), G x := lintegral_count G

private lemma count_level_le_volume_level {d : ℕ} (F : (Fin d → ℤ) → ENNReal)
    (G : (Fin d → ℝ) → ENNReal) (hdom : ∀ (x : Fin d → ℤ) (u : Fin d → ℝ),
      u ∈ unitCube d x → F x ≤ ENNReal.ofReal (Real.exp 1) * G u)
    {lam : ℝ} :
    Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F x} ≤
      volume {u : Fin d → ℝ | ENNReal.ofReal (lam / Real.exp 1) < G u} := by
  let A := {x : Fin d → ℤ | ENNReal.ofReal lam < F x}
  let B := {u : Fin d → ℝ | ENNReal.ofReal (lam / Real.exp 1) < G u}
  have hsub : (⋃ x : A, unitCube d x.1) ⊆ B := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    rcases hu with ⟨⟨x, hx⟩, hux⟩
    change ENNReal.ofReal lam < F x at hx
    change ENNReal.ofReal (lam / Real.exp 1) < G u
    have hlt : ENNReal.ofReal lam < ENNReal.ofReal (Real.exp 1) * G u :=
      lt_of_lt_of_le hx (hdom x u hux)
    have hrew : ENNReal.ofReal lam =
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (lam / Real.exp 1) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    rw [hrew] at hlt
    by_contra hle
    exact not_lt_of_ge (mul_le_mul' le_rfl (not_lt.mp hle)) hlt
  have hdisj : Pairwise (fun x y : A => Disjoint (unitCube d x.1) (unitCube d y.1)) :=
    fun x y hxy => pairwise_disjoint_unitCube d (fun h => hxy (Subtype.ext h))
  have hA_eq : A = ⋃ x : A, ({x.1} : Set (Fin d → ℤ)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, hxy⟩ => hxy ▸ hy⟩
  calc Measure.count A
      = Measure.count (⋃ x : A, ({x.1} : Set (Fin d → ℤ))) := congrArg Measure.count hA_eq
    _ ≤ ∑' x : A, Measure.count ({x.1} : Set (Fin d → ℤ)) := measure_iUnion_le _
    _ = ∑' x : A, volume (unitCube d x.1) := by simp_rw [Measure.count_singleton, volume_unitCube]
    _ = volume (⋃ x : A, unitCube d x.1) :=
        (measure_iUnion hdisj (fun x => measurableSet_unitCube d x.1)).symm
    _ ≤ volume B := measure_mono hsub

/-- Full-Radius Discrete Cross-Polytope & Resolvent `O(d log(1 + d))` Weak-`(1, 1)` Synthesis: combining the unconditional small-scale `2^m`-bucket
strong `(ℓ¹, ℓ¹)` bound with macroscopic unit-cube transference gives
`HasWeakOneOneBound Measure.count (crossPolytopeMaximal d f) (∑' x, ‖f x‖ₑ)
  (2 * bucketCount d + e * C_cont)` (and `≤ (20 * d * log(1 + d) + e * C_cont) ‖f‖_{ℓ¹}`). -/
theorem crossPolytopeMaximal_weakOneOne {d : ℕ} (hd : 1 ≤ d) {C_cont : ℝ}
    (hCont : ContinuousL1BallWeakBound d C_cont) (f : (Fin d → ℤ) → ℝ) :
    HasWeakOneOneBound Measure.count (crossPolytopeMaximal d f)
      (∑' x : (Fin d → ℤ), ‖f x‖ₑ) (2 * (bucketCount d : ℝ) + Real.exp 1 * C_cont) := by
  intro lam hlam
  let F₁ : (Fin d → ℤ) → ENNReal :=
    fun x => ⨆ R : ℕ, ⨆ _ : R ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d R f x)
  let F₂ : (Fin d → ℤ) → ENNReal :=
    fun x => ⨆ R : ℕ, ⨆ _ : d ^ 2 < R, ENNReal.ofReal (crossPolytopeAvg d R f x)
  have hsplit : ∀ x : (Fin d → ℤ), crossPolytopeMaximal d f x ≤ F₁ x ⊔ F₂ x := by
    intro x
    unfold crossPolytopeMaximal
    refine iSup_le (fun R => ?_)
    by_cases hR : R ≤ d ^ 2
    · exact le_sup_of_le_left (le_iSup₂_of_le R hR le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le R (not_le.mp hR) le_rfl)
  have hset :
      {x : Fin d → ℤ | ENNReal.ofReal lam < crossPolytopeMaximal d f x} ⊆
        {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ∪
          {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} := by
    intro x hx
    have hlt := lt_of_lt_of_le hx (hsplit x)
    exact lt_sup_iff.mp hlt
  have hsmall :
      ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} ≤
        ENNReal.ofReal (2 * (bucketCount d : ℝ)) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
    calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x}
        ≤ ∑' x : (Fin d → ℤ), F₁ x := count_weak_of_tsum F₁
      _ ≤ 2 * (bucketCount d : ENNReal) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
          tsum_small_radii_le_bucketCount d f
      _ = ENNReal.ofReal (2 * (bucketCount d : ℝ)) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hdom₂ : ∀ (x : Fin d → ℤ) (u : Fin d → ℝ),
      u ∈ unitCube d x → F₂ x ≤ ENNReal.ofReal (Real.exp 1) * contL1Maximal d (stepEmbed d f) u := by
    intro x u hu
    refine iSup₂_le (fun R hR => ?_)
    have hr_pos : 0 < (R : ℝ) + (d : ℝ) := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    calc ENNReal.ofReal (crossPolytopeAvg d R f x)
        ≤ ENNReal.ofReal (Real.exp 1) *
            ((volume (l1Ball d u ((R : ℝ) + (d : ℝ))))⁻¹ *
              ∫⁻ w in l1Ball d u ((R : ℝ) + (d : ℝ)), ‖stepEmbed d f w‖ₑ) :=
          crossPolytopeAvg_le_exp_mul_contAvg hd hR.le f hu
      _ ≤ ENNReal.ofReal (Real.exp 1) * contL1Maximal d (stepEmbed d f) u :=
          mul_le_mul' le_rfl
            (le_iSup₂_of_le ((R : ℝ) + (d : ℝ)) hr_pos (le_iSup_of_le hr_pos le_rfl))
  have hlarge :
      ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} ≤
        ENNReal.ofReal (Real.exp 1 * C_cont) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
    have hl_div : 0 < lam / Real.exp 1 := div_pos hlam (Real.exp_pos 1)
    have hrew : ENNReal.ofReal lam =
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (lam / Real.exp 1) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    have hlev := count_level_le_volume_level F₂ (contL1Maximal d (stepEmbed d f)) hdom₂ (lam := lam)
    have hw_cont := hCont.2 (stepEmbed d f) (measurable_stepEmbed d f) (lam / Real.exp 1) hl_div
    calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}
        = ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal (lam / Real.exp 1) *
              Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) := by
          rw [← mul_assoc, ← hrew]
      _ ≤ ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal (lam / Real.exp 1) *
              volume {u : Fin d → ℝ |
                ENNReal.ofReal (lam / Real.exp 1) < contL1Maximal d (stepEmbed d f) u}) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hlev)
      _ ≤ ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal C_cont * ∫⁻ w, ‖stepEmbed d f w‖ₑ) :=
          mul_le_mul' le_rfl hw_cont
      _ = ENNReal.ofReal (Real.exp 1 * C_cont) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          rw [lintegral_stepEmbed_eq_tsum, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  calc ENNReal.ofReal lam *
        Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < crossPolytopeMaximal d f x}
      ≤ ENNReal.ofReal lam *
          (Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
            Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x}) :=
        mul_le_mul' le_rfl (le_trans (measure_mono hset) (measure_union_le _ _))
    _ = ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₁ x} +
          ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F₂ x} :=
        mul_add _ _ _
    _ ≤ ENNReal.ofReal (2 * (bucketCount d : ℝ)) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ) +
          ENNReal.ofReal (Real.exp 1 * C_cont) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
        add_le_add hsmall hlarge
    _ = ENNReal.ofReal (2 * (bucketCount d : ℝ) + Real.exp 1 * C_cont) *
          ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        have hC0 := hCont.1
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Corollary: the tensor-product discrete resolvent maximal operator
`G_*^{⊗d}` inherits the identical `O(d log(1 + d))` weak-`(1, 1)` bound on `ℤ^d`. -/
theorem gResolventMaximal_weakOneOne {d : ℕ} (hd : 1 ≤ d) {C_cont : ℝ}
    (hCont : ContinuousL1BallWeakBound d C_cont) (f : (Fin d → ℤ) → ℝ) :
    HasWeakOneOneBound Measure.count (gResolventMaximal d f)
      (∑' x : (Fin d → ℤ), ‖f x‖ₑ) (2 * (bucketCount d : ℝ) + Real.exp 1 * C_cont) := by
  intro lam hlam
  have h := crossPolytopeMaximal_weakOneOne hd hCont f lam hlam
  have hsub :
      {x : Fin d → ℤ | ENNReal.ofReal lam < gResolventMaximal d f x} ⊆
        {x : Fin d → ℤ | ENNReal.ofReal lam < crossPolytopeMaximal d f x} := fun x hx =>
    lt_of_lt_of_le hx
      (le_trans (gResolventMaximal_le_abs d f x) (gResolventMaximalAbs_le_crossPolytopeMaximal d f x))
  exact le_trans (mul_le_mul' le_rfl (measure_mono hsub)) h

/-- Dyadic-Radius Discrete Cross-Polytope `O(log(1 + d))` Weak-`(1, 1)` Synthesis: for `d ≥ 2`, partitioning `{m : 2^m > d²}` into
`L = Nat.clog 2 (d + 1)` congruence classes `m % L = q` yields `d`-lacunary shifted continuous
radii `2^m + d` in each class, giving weak-`(1, 1)` bound
`(2 log_2 d + 1) + ⌈log_2(d + 1)⌉ e C_lac = O(log(1 + d))`. -/
theorem dyadic_crossPolytopeMaximal_weakOneOne {d : ℕ} (hd : 2 ≤ d) {C_lac : ℝ}
    (hLac : ContinuousLacunaryL1WeakBound d C_lac) (f : (Fin d → ℤ) → ℝ) :
    HasWeakOneOneBound Measure.count
      (fun x => ⨆ m : ℕ, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x))
      (∑' x : (Fin d → ℤ), ‖f x‖ₑ)
      (2 * Real.log (d : ℝ) / Real.log 2 + 1 +
        (Nat.clog 2 (d + 1) : ℝ) * Real.exp 1 * C_lac) := by
  intro lam hlam
  have hd1 : 1 ≤ d := by omega
  set L := Nat.clog 2 (d + 1)
  have hL_pos : 0 < L := Nat.clog_pos (by norm_num) (by omega)
  have h2L : (d : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    have hnat : d + 1 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) (d + 1)
    exact_mod_cast hnat
  let F_small : (Fin d → ℤ) → ENNReal :=
    fun x => ⨆ m : ℕ, ⨆ _ : 2 ^ m ≤ d ^ 2, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)
  let F_class : Fin L → (Fin d → ℤ) → ENNReal := fun q x =>
    ⨆ m : ℕ, ⨆ _ : d ^ 2 < 2 ^ m, ⨆ _ : m % L = q.1,
      ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)
  let S_class : Fin L → Set ℝ := fun q =>
    {r : ℝ | ∃ m : ℕ, d ^ 2 < 2 ^ m ∧ m % L = q.1 ∧ r = (2 : ℝ) ^ m + (d : ℝ)}
  have hS_pos : ∀ (q : Fin L), ∀ r ∈ S_class q, 0 < r := by
    intro q r hr
    rcases hr with ⟨m, _, _, rfl⟩
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  have hS_lac : ∀ (q : Fin L), ∀ r₁ ∈ S_class q, ∀ r₂ ∈ S_class q, r₁ < r₂ → (d : ℝ) * r₁ ≤ r₂ := by
    intro q r₁ hr₁ r₂ hr₂ hlt
    rcases hr₁ with ⟨m₁, hm₁, hmod₁, rfl⟩
    rcases hr₂ with ⟨m₂, hm₂, hmod₂, rfl⟩
    have hm12 : m₁ < m₂ := by
      by_contra hge
      have hpow : (2 : ℝ) ^ m₂ ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ (by norm_num) (not_lt.mp hge)
      linarith
    have hgap : m₁ + L ≤ m₂ := by
      have hdiv1 := Nat.div_add_mod m₁ L
      have hdiv2 := Nat.div_add_mod m₂ L
      rw [hmod₁] at hdiv1
      rw [hmod₂] at hdiv2
      have hlt_div : m₁ / L < m₂ / L := by
        by_contra hnd
        have hle_div : m₂ / L ≤ m₁ / L := not_lt.mp hnd
        have : L * (m₂ / L) ≤ L * (m₁ / L) := Nat.mul_le_mul_left L hle_div
        omega
      have hsucc_div : m₁ / L + 1 ≤ m₂ / L := hlt_div
      have : L * (m₁ / L + 1) ≤ L * (m₂ / L) := Nat.mul_le_mul_left L hsucc_div
      have hmul_add : L * (m₁ / L + 1) = L * (m₁ / L) + L := Nat.mul_add_one L (m₁ / L)
      omega
    have hm₁_real : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ m₁ := by
      have : d ^ 2 ≤ 2 ^ m₁ := hm₁.le
      exact_mod_cast this
    have hlac := dyadic_shifted_radius_lacunary hd1 hgap h2L hm₁_real
    have hden : 0 < (2 : ℝ) ^ m₁ + (d : ℝ) := by positivity
    exact ((lt_div_iff₀ hden).mp hlac).le
  have hsplit : ∀ x : (Fin d → ℤ),
      (⨆ m : ℕ, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)) ≤
        F_small x ⊔ ⨆ q : Fin L, F_class q x := by
    intro x
    refine iSup_le (fun m => ?_)
    by_cases hm : 2 ^ m ≤ d ^ 2
    · exact le_sup_of_le_left (le_iSup₂_of_le m hm le_rfl)
    · have hgt : d ^ 2 < 2 ^ m := not_le.mp hm
      let q : Fin L := ⟨m % L, Nat.mod_lt m hL_pos⟩
      refine le_sup_of_le_right (le_iSup_of_le q ?_)
      exact le_iSup₂_of_le m hgt (le_iSup_of_le rfl le_rfl)
  have hset :
      {x : Fin d → ℤ | ENNReal.ofReal lam <
        ⨆ m : ℕ, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)} ⊆
        {x : Fin d → ℤ | ENNReal.ofReal lam < F_small x} ∪
          ⋃ q : Fin L, {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x} := by
    intro x hx
    rcases lt_sup_iff.mp (lt_of_lt_of_le hx (hsplit x)) with h1 | h2
    · exact Or.inl h1
    · rcases lt_iSup_iff.mp h2 with ⟨q, hq⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨q, hq⟩)
  have hsmall_weak :
      ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_small x} ≤
        ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
    le_trans (count_weak_of_tsum F_small) (tsum_small_dyadic_le hd1 f)
  have hclass_weak : ∀ q : Fin L,
      ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x} ≤
        ENNReal.ofReal (Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
    intro q
    have hdom_q : ∀ (x : Fin d → ℤ) (u : Fin d → ℝ),
        u ∈ unitCube d x →
          F_class q x ≤ ENNReal.ofReal (Real.exp 1) * contL1MaximalOn d (S_class q) (stepEmbed d f) u := by
      intro x u hu
      refine iSup₂_le (fun m hm => iSup_le (fun hmod => ?_))
      have hmemS : ((2 ^ m : ℕ) : ℝ) + (d : ℝ) ∈ S_class q := by
        exact ⟨m, hm, hmod, by push_cast; rfl⟩
      have hr_pos : 0 < ((2 ^ m : ℕ) : ℝ) + (d : ℝ) := hS_pos q _ hmemS
      calc ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)
          ≤ ENNReal.ofReal (Real.exp 1) *
              ((volume (l1Ball d u (((2 ^ m : ℕ) : ℝ) + (d : ℝ))))⁻¹ *
                ∫⁻ w in l1Ball d u (((2 ^ m : ℕ) : ℝ) + (d : ℝ)), ‖stepEmbed d f w‖ₑ) :=
            crossPolytopeAvg_le_exp_mul_contAvg hd1 hm.le f hu
        _ ≤ ENNReal.ofReal (Real.exp 1) * contL1MaximalOn d (S_class q) (stepEmbed d f) u :=
            mul_le_mul' le_rfl
              (le_iSup₂_of_le (((2 ^ m : ℕ) : ℝ) + (d : ℝ)) hmemS (le_iSup_of_le hr_pos le_rfl))
    have hl_div : 0 < lam / Real.exp 1 := div_pos hlam (Real.exp_pos 1)
    have hrew : ENNReal.ofReal lam =
        ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (lam / Real.exp 1) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    have hlev_q := count_level_le_volume_level (F_class q)
      (contL1MaximalOn d (S_class q) (stepEmbed d f)) hdom_q (lam := lam)
    have hw_lac := hLac.2 (S_class q) (hS_pos q) (hS_lac q) (stepEmbed d f)
      (measurable_stepEmbed d f) (lam / Real.exp 1) hl_div
    calc ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x}
        = ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal (lam / Real.exp 1) *
              Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x}) := by
          rw [← mul_assoc, ← hrew]
      _ ≤ ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal (lam / Real.exp 1) *
              volume {u : Fin d → ℝ |
                ENNReal.ofReal (lam / Real.exp 1) <
                  contL1MaximalOn d (S_class q) (stepEmbed d f) u}) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hlev_q)
      _ ≤ ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal C_lac * ∫⁻ w, ‖stepEmbed d f w‖ₑ) :=
          mul_le_mul' le_rfl hw_lac
      _ = ENNReal.ofReal (Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          rw [lintegral_stepEmbed_eq_tsum, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  have hunion_classes :
      ENNReal.ofReal lam *
          Measure.count (⋃ q : Fin L, {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x}) ≤
        ENNReal.ofReal ((L : ℝ) * Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
    calc ENNReal.ofReal lam *
          Measure.count (⋃ q : Fin L, {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x})
        ≤ ENNReal.ofReal lam *
            ∑ q : Fin L, Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x} :=
          mul_le_mul' le_rfl (measure_iUnion_fintype_le _ _)
      _ = ∑ q : Fin L,
            ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x} :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin L, ENNReal.ofReal (Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ :=
          Finset.sum_le_sum (fun q _ => hclass_weak q)
      _ = ENNReal.ofReal ((L : ℝ) * Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
          have hClac := hLac.1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L), mul_assoc]
  have hlog_nn : 0 ≤ 2 * Real.log (d : ℝ) / Real.log 2 + 1 := by
    have hd1_r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hd1_r)) hlog2.le) zero_le_one
  have hClac := hLac.1
  calc ENNReal.ofReal lam *
        Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam <
          ⨆ m : ℕ, ENNReal.ofReal (crossPolytopeAvg d (2 ^ m) f x)}
      ≤ ENNReal.ofReal lam *
          (Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_small x} +
            Measure.count (⋃ q : Fin L, {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x})) :=
        mul_le_mul' le_rfl (le_trans (measure_mono hset) (measure_union_le _ _))
    _ = ENNReal.ofReal lam * Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < F_small x} +
          ENNReal.ofReal lam *
            Measure.count (⋃ q : Fin L, {x : Fin d → ℤ | ENNReal.ofReal lam < F_class q x}) :=
        mul_add _ _ _
    _ ≤ ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ) +
          ENNReal.ofReal ((L : ℝ) * Real.exp 1 * C_lac) * (∑' x : (Fin d → ℤ), ‖f x‖ₑ) :=
        add_le_add hsmall_weak hunion_classes
    _ = ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1 +
          (L : ℝ) * Real.exp 1 * C_lac) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
        rw [← add_mul, ← ENNReal.ofReal_add hlog_nn (by positivity)]

end DiscreteLatticeBounds
