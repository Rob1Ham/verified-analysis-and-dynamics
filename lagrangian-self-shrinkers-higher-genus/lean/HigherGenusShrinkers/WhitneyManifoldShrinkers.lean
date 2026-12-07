import HigherGenusShrinkers.RegularSurfaceManifolds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed Smooth Oriented `S²` (`g = 0`) and `T²` (`g = 1`) Self-Shrinker Manifolds in Pure Mathlib4

Constructs the closed, compact, connected, Hausdorff, oriented smooth 2-manifolds for genus `0`
and genus `1` as regular level-set surfaces in `ℝ³`, and proves **100% unconditionally** in pure
Mathlib4 `v4.36.0` that they carry smooth Lagrangian self-shrinker immersions for the fourth-order
flow `∂ₜF = J∇_g div_g(JH)` (`J∇_g div_g(JH) = -c F^⊥` in every manifold chart):

1. **General `n`-dimensional radial Whitney shrinker `whitneyRad n σ : Ek n → Amb n` (`σ² = 1`):**
   Direct polynomial-profile evaluation of `fderiv`, `meanCurv`, `flowPot`, `flowVel`, and `perpOf`
   with zero `Real.rpow` or `Real.sqrt`, proving `flowVel = -2n(n + 2) • perpOf` for all `n ≥ 1`
   and both chiralities `σ = ±1` (`c₁ = 6` at `n = 1`, `c₂ = 16` at `n = 2`).
2. **Orthogonal 2-curve product shrinker `prodCurve γ₁ γ₂ : E2 → Amb 2`:**
   Proves for arbitrary `C^∞` 1D immersions `γ₁, γ₂ : Ek 1 → Amb 1` that `meanCurv`, `flowPot`,
   `flowVel`, and `perpOf` split orthogonally across the two factors, yielding `c = 6` on
   `W_{1, σ₁} × W_{1, σ₂}`.
3. **Closed oriented genus-`0` surface `SphereSurface := RegularSurface spherePhi` (`S² ⊂ ℝ³`):**
   Compact, connected, Hausdorff, oriented `C^∞` 2-manifold carrying the global ambient-smooth
   Whitney immersion `W2Surf(x, y, z) = ((1 - i z)/(1 + z²)) (x, y)` with `c = 16`.
4. **Closed oriented genus-`1` surface `TorusSurface := RegularSurface torusPhi` (`T² ⊂ ℝ³`):**
   Compact, connected, Hausdorff, oriented `C^∞` quartic torus `{z² = 16 - (x² + y² - 5)²} ⊂ ℝ³`
   carrying the product Whitney immersion `W1xW1Surf : TorusSurface → Amb 2` with `c = 6`.
-/

noncomputable section

open Classical Set Filter Finset Function
open scoped Manifold Topology ContDiff InnerProductSpace RealInnerProductSpace BigOperators

namespace HigherGenusShrinkers

/-! ## 1. Basis Helpers, Ambient `ℝⁿ ⊕ ℝⁿ` Embeddings, & Lagrangian Normal Decomposition -/

theorem eCoord_apply {k : ℕ} (i j : Fin k) :
    (eCoord i : Ek k) j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℝ) j

theorem inner_eCoord {k : ℕ} (i j : Fin k) :
    ⟪(eCoord i : Ek k), eCoord j⟫ = if i = j then 1 else 0 := by
  simp only [PiLp.inner_apply, eCoord_apply, RCLike.inner_apply, conj_trivial]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem inner_right_eCoord {k : ℕ} (y : Ek k) (i : Fin k) :
    ⟪y, (eCoord i : Ek k)⟫ = y i := by
  simp [PiLp.inner_apply]

theorem inner_left_eCoord {k : ℕ} (i : Fin k) (y : Ek k) :
    ⟪(eCoord i : Ek k), y⟫ = y i := by
  rw [real_inner_comm, inner_right_eCoord]

/-- Continuous linear embedding `u ↦ (u, 0)` of the real subspace `Ek n` into `Amb n`. -/
def inlAmbLin (n : ℕ) : Ek n →ₗ[ℝ] Amb n where
  toFun u := WithLp.toLp 2 (Sum.elim u 0)
  map_add' u v := by ext s; cases s <;> simp
  map_smul' c u := by ext s; cases s <;> simp

def inlAmb (n : ℕ) : Ek n →L[ℝ] Amb n := (inlAmbLin n).toContinuousLinearMap

/-- Continuous linear embedding `v ↦ (0, v)` of the imaginary subspace `Ek n` into `Amb n`. -/
def inrAmbLin (n : ℕ) : Ek n →ₗ[ℝ] Amb n where
  toFun v := WithLp.toLp 2 (Sum.elim 0 v)
  map_add' u v := by ext s; cases s <;> simp
  map_smul' c u := by ext s; cases s <;> simp

def inrAmb (n : ℕ) : Ek n →L[ℝ] Amb n := (inrAmbLin n).toContinuousLinearMap

/-- Pair `(u, v) ∈ Ek n × Ek n` viewed in `Amb n ≅ ℂⁿ`. -/
def ambPair {n : ℕ} (u v : Ek n) : Amb n := inlAmb n u + inrAmb n v

@[simp] theorem ambPair_inl {n : ℕ} (u v : Ek n) (j : Fin n) :
    ambPair u v (Sum.inl j) = u j := by
  simp [ambPair, inlAmb, inrAmb, inlAmbLin, inrAmbLin]

@[simp] theorem ambPair_inr {n : ℕ} (u v : Ek n) (j : Fin n) :
    ambPair u v (Sum.inr j) = v j := by
  simp [ambPair, inlAmb, inrAmb, inlAmbLin, inrAmbLin]

theorem ambPair_add {n : ℕ} (u₁ v₁ u₂ v₂ : Ek n) :
    ambPair (u₁ + u₂) (v₁ + v₂) = ambPair u₁ v₁ + ambPair u₂ v₂ := by
  simp only [ambPair, map_add]; abel

theorem ambPair_smul {n : ℕ} (c : ℝ) (u v : Ek n) :
    ambPair (c • u) (c • v) = c • ambPair u v := by
  simp only [ambPair, map_smul, smul_add]

theorem JAmb_ambPair {n : ℕ} (u v : Ek n) :
    JAmb n (ambPair u v) = ambPair (-v) u := by
  ext s; cases s <;> simp

theorem inner_ambPair {n : ℕ} (u₁ v₁ u₂ v₂ : Ek n) :
    ⟪ambPair u₁ v₁, ambPair u₂ v₂⟫ = ⟪u₁, u₂⟫ + ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, ambPair_inl, ambPair_inr]

/-- Second Fréchet derivative evaluation via first-order vector directional derivative. -/
theorem fderiv_fderiv_apply {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Ek k → V} {U : Set (Ek k)} (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    {y : Ek k} (hy : y ∈ U) (u v : Ek k) :
    fderiv ℝ (fderiv ℝ X) y u v = fderiv ℝ (fun z => fderiv ℝ X z v) y u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ X) y :=
    ((hX.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  let ev : (Ek k →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have hc := (ev.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have := congrArg (fun L : Ek k →L[ℝ] V => L u) hc
  exact this.symm

/-- If `w` is orthogonal to `range L`, then `perpOf L w = w`. -/
theorem perpOf_eq_self_of_orthog {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Ek k →L[ℝ] V) {w : V} (horth : ∀ a : Ek k, ⟪w, L a⟫ = 0) :
    perpOf L w = w := by
  have hzero : ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) w).comp L = 0 := by
    ext a; exact horth a
  simp [perpOf, hzero]

/-- **Lagrangian Normal Decomposition Lemma:**
For an injective Lagrangian linear map `L : Ek k →L[ℝ] V` (`∀ a b, ⟪J(L a), L b⟫ = 0`),
if `v = L u + J (L z)`, then `perpOf L v = J (L z)` immediately! -/
theorem perpOf_eq_of_lag_decomp {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : V →L[ℝ] V) {L : Ek k →L[ℝ] V} (hL : Function.Injective L)
    (hLag : ∀ a b : Ek k, ⟪J (L a), L b⟫ = 0) (v : V) (u z : Ek k)
    (hdecomp : v = L u + J (L z)) :
    perpOf L v = J (L z) := by
  rw [hdecomp, perpOf_add, perpOf_apply_self hL, zero_add]
  exact perpOf_eq_self_of_orthog L (fun a => hLag z a)

/-! ## 2. General `n`-Dimensional Radial Whitney Shrinker `whitneyRad n σ` (`σ² = 1`) -/

section RadialCalculus

variable {n : ℕ}

theorem hasFDerivAt_inner_self (y : Ek n) :
    HasFDerivAt (fun z : Ek n => ⟪z, z⟫) ((2 : ℝ) • innerSL ℝ y) y := by
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y))
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
    id_eq, real_inner_comm v y]
  ring

/-- Radial vector map `y ↦ a(⟪y, y⟫) • y` on `Ek n`. -/
def radVec (a : ℝ → ℝ) (y : Ek n) : Ek n := a ⟪y, y⟫ • y

/-- Exact Fréchet derivative of `radVec a` when `HasDerivAt a (a' t) t`. -/
def radVecDeriv (a a' : ℝ → ℝ) (y : Ek n) : Ek n →L[ℝ] Ek n :=
  a ⟪y, y⟫ • ContinuousLinearMap.id ℝ (Ek n) +
    (2 * a' ⟪y, y⟫) • (innerSL ℝ y).smulRight y

theorem radVecDeriv_apply (a a' : ℝ → ℝ) (y v : Ek n) :
    radVecDeriv a a' y v = a ⟪y, y⟫ • v + (2 * a' ⟪y, y⟫ * ⟪y, v⟫) • y := by
  simp [radVecDeriv, smul_smul, mul_assoc]

theorem hasFDerivAt_radVec {a a' : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (a' t) t) (y : Ek n) :
    HasFDerivAt (radVec a) (radVecDeriv a a' y) y := by
  have ht : HasFDerivAt (fun z : Ek n => a ⟪z, z⟫) ((2 * a' ⟪y, y⟫) • innerSL ℝ y) y := by
    refine (HasDerivAt.comp_hasFDerivAt (f := fun z : Ek n => ⟪z, z⟫) y
      (ha ⟪y, y⟫) (hasFDerivAt_inner_self y)).congr_fderiv ?_
    ext v; simp; ring
  refine (ht.smul (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv ?_
  ext v
  simp only [radVecDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, id_eq]

theorem contDiff_radVec {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (radVec a : Ek n → Ek n) :=
  (ha.comp (contDiff_id.inner ℝ contDiff_id)).smul contDiff_id

/-- Directional derivative of `z ↦ radVecDeriv a a' z v` in direction `u`. -/
theorem hasFDerivAt_radVecDeriv_apply {a a' a'' : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (a' t) t) (ha' : ∀ t, HasDerivAt a' (a'' t) t)
    (y v : Ek n) :
    HasFDerivAt (fun z : Ek n => radVecDeriv a a' z v)
      ((2 * a' ⟪y, y⟫) • ((innerSL ℝ y).smulRight v + (innerSL ℝ v).smulRight y) +
        (2 * a' ⟪y, y⟫ * ⟪y, v⟫) • ContinuousLinearMap.id ℝ (Ek n) +
        (4 * a'' ⟪y, y⟫ * ⟪y, v⟫) • (innerSL ℝ y).smulRight y) y := by
  have heq : (fun z : Ek n => radVecDeriv a a' z v) =
      fun z : Ek n => a ⟪z, z⟫ • v + ((2 * a' ⟪z, z⟫) * ⟪z, v⟫) • z := by
    funext z; exact radVecDeriv_apply a a' z v
  rw [heq]
  have h_a : HasFDerivAt (fun z : Ek n => a ⟪z, z⟫) ((2 * a' ⟪y, y⟫) • innerSL ℝ y) y := by
    refine (HasDerivAt.comp_hasFDerivAt (f := fun z : Ek n => ⟪z, z⟫) y
      (ha ⟪y, y⟫) (hasFDerivAt_inner_self y)).congr_fderiv ?_
    ext u; simp; ring
  have h_2a' : HasFDerivAt (fun z : Ek n => 2 * a' ⟪z, z⟫)
      ((4 * a'' ⟪y, y⟫) • innerSL ℝ y) y := by
    refine (HasDerivAt.comp_hasFDerivAt (f := fun z : Ek n => ⟪z, z⟫) y
      ((ha' ⟪y, y⟫).const_mul 2) (hasFDerivAt_inner_self y)).congr_fderiv ?_
    ext u; simp; ring
  have h_zv : HasFDerivAt (fun z : Ek n => ⟪z, v⟫) (innerSL ℝ v) y := by
    have heqv : (fun z : Ek n => ⟪z, v⟫) = fun z : Ek n => innerSL ℝ v z := by
      funext z; simp [real_inner_comm]
    rw [heqv]
    exact (innerSL ℝ v).hasFDerivAt
  have h_prod : HasFDerivAt (fun z : Ek n => (2 * a' ⟪z, z⟫) * ⟪z, v⟫)
      ((2 * a' ⟪y, y⟫) • innerSL ℝ v + ⟪y, v⟫ • ((4 * a'' ⟪y, y⟫) • innerSL ℝ y)) y :=
    h_2a'.mul h_zv
  have h1 := h_a.smul_const v
  have h2 := h_prod.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  refine (h1.add h2).congr_fderiv ?_
  ext u i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, id_eq]
  ring

end RadialCalculus

/-! ### Exact Rational Profiles `wA`, `wB`, `wP`, `wQ` and Their Derivatives -/

def wA (t : ℝ) : ℝ := (1 + t) / (1 + t ^ 2)
def wA' (t : ℝ) : ℝ := (1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2
def wA'' (t : ℝ) : ℝ := 2 * (-1 - 3 * t + 3 * t ^ 2 + t ^ 3) / (1 + t ^ 2) ^ 3

def wB (t : ℝ) : ℝ := (t - 1) / (1 + t ^ 2)
def wB' (t : ℝ) : ℝ := (1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2
def wB'' (t : ℝ) : ℝ := 2 * (1 - 3 * t - 3 * t ^ 2 + t ^ 3) / (1 + t ^ 2) ^ 3

theorem denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

theorem contDiff_wA : ContDiff ℝ ∞ wA :=
  (contDiff_const.add contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    (fun t => (denom_pos t).ne')

theorem contDiff_wB : ContDiff ℝ ∞ wB :=
  (contDiff_id.sub contDiff_const).div (contDiff_const.add (contDiff_id.pow 2))
    (fun t => (denom_pos t).ne')

private lemma hasDerivAt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
  refine ((hasDerivAt_pow 2 t).const_add 1).congr_deriv ?_
  ring

private lemma hasDerivAt_one_add_sq_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
  have h := (hasDerivAt_one_add_sq t).pow 2
  change HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) _ t at h
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_wA (t : ℝ) : HasDerivAt wA (wA' t) t := by
  have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  refine (hnum.div (hasDerivAt_one_add_sq t) (denom_pos t).ne').congr_deriv ?_
  dsimp [wA']; have := (denom_pos t).ne'; field_simp; ring

theorem hasDerivAt_wA' (t : ℝ) : HasDerivAt wA' (wA'' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
    refine (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s : ℝ => 1 - 2 * s - s ^ 2) (-2 - 2 * t) t := by
    have h := h1.sub (hasDerivAt_pow 2 t)
    change HasDerivAt (fun s : ℝ => 1 - 2 * s - s ^ 2) _ t at h
    exact h.congr_deriv (by ring)
  have hne : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos t).ne'
  refine (hnum.div (hasDerivAt_one_add_sq_sq t) hne).congr_deriv ?_
  dsimp [wA'']; have := (denom_pos t).ne'; field_simp; ring

theorem hasDerivAt_wB (t : ℝ) : HasDerivAt wB (wB' t) t := by
  have hnum : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  refine (hnum.div (hasDerivAt_one_add_sq t) (denom_pos t).ne').congr_deriv ?_
  dsimp [wB']; have := (denom_pos t).ne'; field_simp; ring

theorem hasDerivAt_wB' (t : ℝ) : HasDerivAt wB' (wB'' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
    refine (((hasDerivAt_id t).const_mul 2).const_add 1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s : ℝ => 1 + 2 * s - s ^ 2) (2 - 2 * t) t := by
    have h := h1.sub (hasDerivAt_pow 2 t)
    change HasDerivAt (fun s : ℝ => 1 + 2 * s - s ^ 2) _ t at h
    exact h.congr_deriv (by ring)
  have hne : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos t).ne'
  refine (hnum.div (hasDerivAt_one_add_sq_sq t) hne).congr_deriv ?_
  dsimp [wB'']; have := (denom_pos t).ne'; field_simp; ring

/-- Stereographic radial Whitney map `X_{n, σ}(y) = (wA(‖y‖²) y, σ wB(‖y‖²) y)` (`σ² = 1`). -/
def whitneyRad (n : ℕ) (σ : ℝ) (y : Ek n) : Amb n :=
  ambPair (radVec wA y) (radVec (fun t => σ * wB t) y)

theorem contDiff_whitneyRad (n : ℕ) (σ : ℝ) : ContDiff ℝ ∞ (whitneyRad n σ) := by
  unfold whitneyRad ambPair
  exact ((inlAmb n).contDiff.comp (contDiff_radVec contDiff_wA)).add
    ((inrAmb n).contDiff.comp (contDiff_radVec (contDiff_const.mul contDiff_wB)))

/-- Explicit Fréchet derivative of `whitneyRad n σ` at `y : Ek n`. -/
def whitneyRadDeriv (n : ℕ) (σ : ℝ) (y : Ek n) : Ek n →L[ℝ] Amb n :=
  (inlAmb n).comp (radVecDeriv wA wA' y) +
    (inrAmb n).comp (radVecDeriv (fun t => σ * wB t) (fun t => σ * wB' t) y)

theorem hasFDerivAt_whitneyRad (n : ℕ) (σ : ℝ) (y : Ek n) :
    HasFDerivAt (whitneyRad n σ) (whitneyRadDeriv n σ y) y :=
  ((inlAmb n).hasFDerivAt.comp y (hasFDerivAt_radVec hasDerivAt_wA y)).add
    ((inrAmb n).hasFDerivAt.comp y
      (hasFDerivAt_radVec (fun t => (hasDerivAt_wB t).const_mul σ) y))

theorem fderiv_whitneyRad (n : ℕ) (σ : ℝ) (y : Ek n) :
    fderiv ℝ (whitneyRad n σ) y = whitneyRadDeriv n σ y :=
  (hasFDerivAt_whitneyRad n σ y).fderiv

theorem whitneyRadDeriv_apply (n : ℕ) (σ : ℝ) (y v : Ek n) :
    whitneyRadDeriv n σ y v =
      ambPair (wA ⟪y, y⟫ • v + (2 * wA' ⟪y, y⟫ * ⟪y, v⟫) • y)
        ((σ * wB ⟪y, y⟫) • v + (2 * (σ * wB' ⟪y, y⟫) * ⟪y, v⟫) • y) := by
  simp [whitneyRadDeriv, ambPair, radVecDeriv_apply]

/-- Conformality of `whitneyRad n σ`: `⟪DX(y) u, DX(y) v⟫ = (2 / (1 + ‖y‖⁴)) ⟪u, v⟫`. -/
theorem inner_whitneyRadDeriv {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y u v : Ek n) :
    ⟪whitneyRadDeriv n σ y u, whitneyRadDeriv n σ y v⟫ =
      (2 / (1 + ⟪y, y⟫ ^ 2)) * ⟪u, v⟫ := by
  set t : ℝ := ⟪y, y⟫
  rw [whitneyRadDeriv_apply, whitneyRadDeriv_apply, inner_ambPair]
  have hcomm_u : ⟪u, y⟫ = ⟪y, u⟫ := real_inner_comm y u
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hcomm_u]
  have hd : 1 + t ^ 2 ≠ 0 := (denom_pos t).ne'
  have hcalc : wA t ^ 2 + (σ * wB t) ^ 2 = 2 / (1 + t ^ 2) := by
    dsimp [wA, wB]
    rw [div_pow, mul_pow, div_pow, hσ]
    field_simp; ring
  have hrad :
      4 * wA t * wA' t + 4 * t * wA' t ^ 2 +
      (4 * (σ * wB t) * (σ * wB' t) + 4 * t * (σ * wB' t) ^ 2) = 0 := by
    dsimp [wA, wA', wB, wB']
    have : 4 * ((1 + t) / (1 + t ^ 2)) * ((1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) +
        4 * t * ((1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) ^ 2 +
        (4 * (σ * ((t - 1) / (1 + t ^ 2))) * (σ * ((1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2)) +
          4 * t * (σ * ((1 + 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2)) ^ 2) =
        ((4 * (1 + t) * (1 - 2 * t - t ^ 2) * (1 + t ^ 2) + 4 * t * (1 - 2 * t - t ^ 2) ^ 2) +
          σ ^ 2 * (4 * (t - 1) * (1 + 2 * t - t ^ 2) * (1 + t ^ 2) +
            4 * t * (1 + 2 * t - t ^ 2) ^ 2)) / (1 + t ^ 2) ^ 4 := by
      field_simp
    rw [this, hσ]; ring
  dsimp only [t] at hcalc hrad ⊢
  linear_combination ⟪u, v⟫ * hcalc + ⟪y, u⟫ * ⟪y, v⟫ * hrad

/-- Lagrangianity of `whitneyRad n σ`: `⟪J(DX(y) u), DX(y) v⟫ = 0`. -/
theorem lagrangian_whitneyRadDeriv {n : ℕ} (σ : ℝ) (y u v : Ek n) :
    ⟪JAmb n (whitneyRadDeriv n σ y u), whitneyRadDeriv n σ y v⟫ = 0 := by
  rw [whitneyRadDeriv_apply, whitneyRadDeriv_apply, JAmb_ambPair, inner_ambPair]
  simp only [neg_add_rev, inner_add_left, inner_add_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u y, real_inner_comm v y]
  ring

theorem orthog_whitneyRadDeriv {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) (i j : Fin n) :
    ⟪fderiv ℝ (whitneyRad n σ) y (eCoord i), fderiv ℝ (whitneyRad n σ) y (eCoord j)⟫ =
      if i = j then 2 / (1 + ⟪y, y⟫ ^ 2) else 0 := by
  rw [fderiv_whitneyRad, inner_whitneyRadDeriv hσ, inner_eCoord]
  split_ifs <;> ring

theorem injective_fderiv_whitneyRad {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    Function.Injective (fderiv ℝ (whitneyRad n σ) y) :=
  injective_of_orthogonal (orthog_whitneyRadDeriv hσ y)
    (fun _ => div_ne_zero two_ne_zero (denom_pos ⟪y, y⟫).ne')

/-- Closed-form radial image `DX_{n, σ}(y)(y)`. -/
def wP (t : ℝ) : ℝ := (1 + 3 * t - 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2
def wQ (t : ℝ) : ℝ := (-1 + 3 * t + 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2

theorem whitneyRadDeriv_self (n : ℕ) (σ : ℝ) (y : Ek n) :
    whitneyRadDeriv n σ y y =
      ambPair (wP ⟪y, y⟫ • y) ((σ * wQ ⟪y, y⟫) • y) := by
  set t : ℝ := ⟪y, y⟫
  rw [whitneyRadDeriv_apply]
  change ambPair (wA t • y + (2 * wA' t * t) • y)
    ((σ * wB t) • y + (2 * (σ * wB' t) * t) • y) =
    ambPair (wP t • y) ((σ * wQ t) • y)
  rw [← add_smul, ← add_smul]
  congr 1
  · congr 1; dsimp [wA, wA', wP]; have := (denom_pos t).ne'; field_simp; ring
  · congr 1; dsimp [wB, wB', wQ]; have := (denom_pos t).ne'; field_simp; ring

/-- Exact normal projection of `whitneyRad n σ y`:
`perpOf (DX y) (X y) = (-2 σ t / (1 + t²)) • J(DX(y) y)`. -/
theorem perpOf_whitneyRad {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    perpOf (fderiv ℝ (whitneyRad n σ) y) (whitneyRad n σ y) =
      ((-2 * σ * ⟪y, y⟫) / (1 + ⟪y, y⟫ ^ 2)) • JAmb n (whitneyRadDeriv n σ y y) := by
  set t : ℝ := ⟪y, y⟫
  have hinj := injective_fderiv_whitneyRad hσ y
  rw [fderiv_whitneyRad] at hinj ⊢
  let cTan : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let cPerp : ℝ := (-2 * σ * t) / (1 + t ^ 2)
  rw [perpOf_eq_of_lag_decomp (JAmb n) hinj (lagrangian_whitneyRadDeriv σ y)
    (whitneyRad n σ y) (cTan • y) (cPerp • y)]
  · simp [map_smul, cPerp]
  · rw [map_smul, map_smul, map_smul, whitneyRadDeriv_self, JAmb_ambPair,
      ← ambPair_smul, ← ambPair_smul, ← ambPair_add]
    simp only [whitneyRad, radVec, smul_smul, ← neg_smul, ← add_smul]
    have hd : 1 + t ^ 2 ≠ 0 := (denom_pos t).ne'
    congr 1
    · congr 1
      dsimp [wA, wP, wQ, cTan, cPerp]
      have hcalc : (1 + t) / (1 + t ^ 2) =
          (1 - t ^ 2) / (1 + t ^ 2) * ((1 + 3 * t - 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2) -
          (-2 * t) / (1 + t ^ 2) * σ ^ 2 * ((-1 + 3 * t + 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2) := by
        rw [hσ]; field_simp; ring
      dsimp only [t] at hcalc
      linear_combination hcalc
    · congr 1
      dsimp [wB, wP, wQ, cTan, cPerp, t]
      have hd' : 1 + ⟪y, y⟫ ^ 2 ≠ 0 := hd
      field_simp; ring

/-- Exact Euclidean Laplacian `∑ᵢ D²X(y)(eᵢ, eᵢ)` of `whitneyRad n σ`. -/
theorem sum_hess_whitneyRad (n : ℕ) (σ : ℝ) (y : Ek n) :
    ∑ i : Fin n, fderiv ℝ (fderiv ℝ (whitneyRad n σ)) y (eCoord i) (eCoord i) =
      ambPair ((2 * ((n : ℝ) + 2) * wA' ⟪y, y⟫ + 4 * ⟪y, y⟫ * wA'' ⟪y, y⟫) • y)
        ((2 * ((n : ℝ) + 2) * (σ * wB' ⟪y, y⟫) + 4 * ⟪y, y⟫ * (σ * wB'' ⟪y, y⟫)) • y) := by
  set t : ℝ := ⟪y, y⟫
  have hs : ContDiffOn ℝ ∞ (whitneyRad n σ) Set.univ := (contDiff_whitneyRad n σ).contDiffOn
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (whitneyRad n σ)) y (eCoord i) (eCoord i) =
        ambPair ((4 * wA' t * y i) • eCoord i +
            (2 * wA' t + 4 * wA'' t * (y i) ^ 2) • y)
          ((4 * (σ * wB' t) * y i) • eCoord i +
            (2 * (σ * wB' t) + 4 * (σ * wB'' t) * (y i) ^ 2) • y) := by
    intro i
    rw [fderiv_fderiv_apply isOpen_univ hs (mem_univ y)]
    have heq : (fun z => fderiv ℝ (whitneyRad n σ) z (eCoord i)) =
        fun z => (inlAmb n) (radVecDeriv wA wA' z (eCoord i)) +
          (inrAmb n) (radVecDeriv (fun s => σ * wB s) (fun s => σ * wB' s) z (eCoord i)) := by
      funext z; simp [fderiv_whitneyRad, whitneyRadDeriv]
    rw [heq]
    have hd1 := (inlAmb n).hasFDerivAt.comp y
      (hasFDerivAt_radVecDeriv_apply hasDerivAt_wA hasDerivAt_wA' y (eCoord i))
    have hd2 := (inrAmb n).hasFDerivAt.comp y
      (hasFDerivAt_radVecDeriv_apply (fun s => (hasDerivAt_wB s).const_mul σ)
        (fun s => (hasDerivAt_wB' s).const_mul σ) y (eCoord i))
    have hd12 : HasFDerivAt
        (fun z => (inlAmb n) (radVecDeriv wA wA' z (eCoord i)) +
          (inrAmb n) (radVecDeriv (fun s => σ * wB s) (fun s => σ * wB' s) z (eCoord i))) _ y :=
      hd1.add hd2
    rw [hd12.fderiv]
    have hyi : ⟪y, (eCoord i : Ek n)⟫ = y i := inner_right_eCoord y i
    have hee : ⟪(eCoord i : Ek n), eCoord i⟫ = 1 := by rw [inner_eCoord]; simp
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      hyi, hee]
    ext s
    cases s <;> simp [ambPair, inlAmb, inrAmb, inlAmbLin, inrAmbLin, t] <;> ring
  simp_rw [hterm]
  have hsum_y : ∑ i : Fin n, y i • (eCoord i : Ek n) = y := sum_projCoord_smul y
  have hsum_sq : ∑ i : Fin n, (y i) ^ 2 = t := by
    simp only [t, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_pair : ∀ (f g : Fin n → Ek n),
      ∑ i : Fin n, ambPair (f i) (g i) = ambPair (∑ i, f i) (∑ i, g i) := by
    intro f g
    simp [ambPair, map_sum, Finset.sum_add_distrib]
  rw [hsum_pair]
  congr 1
  · simp only [Finset.sum_add_distrib, add_smul]
    have h1 : ∑ i : Fin n, (4 * wA' t * y i) • (eCoord i : Ek n) = (4 * wA' t) • y := by
      conv_rhs => rw [← hsum_y]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    have h2 : ∑ i : Fin n, (2 * wA' t) • y = ((n : ℝ) * (2 * wA' t)) • y := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h3 : ∑ i : Fin n, (4 * wA'' t * (y i) ^ 2) • y = (4 * wA'' t * t) • y := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, hsum_sq]
    rw [h1, h2, h3]
    simp only [← add_smul]
    congr 1; ring
  · simp only [Finset.sum_add_distrib, add_smul]
    have h1 : ∑ i : Fin n, (4 * (σ * wB' t) * y i) • (eCoord i : Ek n) =
        (4 * (σ * wB' t)) • y := by
      conv_rhs => rw [← hsum_y]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    have h2 : ∑ i : Fin n, (2 * (σ * wB' t)) • y = ((n : ℝ) * (2 * (σ * wB' t))) • y := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h3 : ∑ i : Fin n, (4 * (σ * wB'' t) * (y i) ^ 2) • y = (4 * (σ * wB'' t) * t) • y := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, hsum_sq]
    rw [h1, h2, h3]
    simp only [← add_smul]
    congr 1; ring

/-- Exact mean curvature vector of `whitneyRad n σ`:
`meanCurv (whitneyRad n σ) y = (σ * (n + 2)) • J(DX(y) y)`. -/
theorem meanCurv_whitneyRad {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    meanCurv (whitneyRad n σ) y =
      (σ * ((n : ℝ) + 2)) • JAmb n (whitneyRadDeriv n σ y y) := by
  set t : ℝ := ⟪y, y⟫
  have hd_ne : (2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero two_ne_zero (denom_pos t).ne'
  have horth := orthog_whitneyRadDeriv hσ y
  have hinj := injective_fderiv_whitneyRad hσ y
  unfold meanCurv HOf trOf
  simp_rw [ginvOf_proj_of_orthogonal horth (fun _ => hd_ne)]
  have hpull : ∑ i : Fin n,
      perpOf (fderiv ℝ (whitneyRad n σ) y)
        (fderiv ℝ (fderiv ℝ (whitneyRad n σ)) y (eCoord i) ((2 / (1 + t ^ 2))⁻¹ • eCoord i)) =
      (2 / (1 + t ^ 2))⁻¹ • perpOf (fderiv ℝ (whitneyRad n σ) y)
        (∑ i : Fin n, fderiv ℝ (fderiv ℝ (whitneyRad n σ)) y (eCoord i) (eCoord i)) := by
    simp only [ContinuousLinearMap.map_smul]
    change ∑ i : Fin n, (perpLin (fderiv ℝ (whitneyRad n σ) y))
        ((2 / (1 + t ^ 2))⁻¹ • fderiv ℝ (fderiv ℝ (whitneyRad n σ)) y (eCoord i) (eCoord i)) = _
    simp only [map_smul, ← Finset.smul_sum, ← map_sum]
    rfl
  rw [hpull, sum_hess_whitneyRad, fderiv_whitneyRad]
  rw [fderiv_whitneyRad] at hinj
  let cTan : ℝ := (2 * ((n : ℝ) - 2) * t) / (1 + t ^ 2)
  let cPerp : ℝ := (2 * σ * ((n : ℝ) + 2)) / (1 + t ^ 2)
  rw [perpOf_eq_of_lag_decomp (JAmb n) hinj (lagrangian_whitneyRadDeriv σ y)
    _ (cTan • y) (cPerp • y)]
  · rw [map_smul, map_smul, smul_smul]
    congr 1
    dsimp [cPerp]; have := (denom_pos t).ne'; field_simp
  · rw [map_smul, map_smul, map_smul, whitneyRadDeriv_self, JAmb_ambPair,
      ← ambPair_smul, ← ambPair_smul, ← ambPair_add]
    simp only [smul_smul, ← neg_smul, ← add_smul]
    have hd : 1 + t ^ 2 ≠ 0 := (denom_pos t).ne'
    congr 1
    · congr 1
      dsimp [wA', wA'', wP, wQ, cTan, cPerp]
      have hcalc :
          2 * ((n : ℝ) + 2) * ((1 - 2 * t - t ^ 2) / (1 + t ^ 2) ^ 2) +
          4 * t * (2 * (-1 - 3 * t + 3 * t ^ 2 + t ^ 3) / (1 + t ^ 2) ^ 3) =
          (2 * ((n : ℝ) - 2) * t) / (1 + t ^ 2) * ((1 + 3 * t - 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2) -
          (2 * ((n : ℝ) + 2)) / (1 + t ^ 2) * σ ^ 2 *
            ((-1 + 3 * t + 3 * t ^ 2 - t ^ 3) / (1 + t ^ 2) ^ 2) := by
        rw [hσ]; field_simp; ring
      dsimp only [t] at hcalc
      linear_combination hcalc
    · congr 1
      dsimp [wB', wB'', wP, wQ, cTan, cPerp, t]
      have hd' : 1 + ⟪y, y⟫ ^ 2 ≠ 0 := hd
      field_simp; ring

theorem JAmb_meanCurv_whitneyRad {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    JAmb n (meanCurv (whitneyRad n σ) y) =
      (-(σ * ((n : ℝ) + 2))) •
        ambPair (radVec wP y) (radVec (fun t => σ * wQ t) y) := by
  rw [meanCurv_whitneyRad hσ, map_smul, JAmb_sq, smul_neg, ← neg_smul, whitneyRadDeriv_self]
  rfl

def wP' (t : ℝ) : ℝ := (3 - 10 * t - 12 * t ^ 2 + 6 * t ^ 3 + t ^ 4) / (1 + t ^ 2) ^ 3
def wQ' (t : ℝ) : ℝ := (3 + 10 * t - 12 * t ^ 2 - 6 * t ^ 3 + t ^ 4) / (1 + t ^ 2) ^ 3

theorem hasDerivAt_wP (t : ℝ) : HasDerivAt wP (wP' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 3 * s) 3 t :=
    (((hasDerivAt_id t).const_mul 3).const_add 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => 1 + 3 * s - 3 * s ^ 2) (3 - 6 * t) t := by
    have h := h1.sub ((hasDerivAt_pow 2 t).const_mul 3)
    change HasDerivAt (fun s : ℝ => 1 + 3 * s - 3 * s ^ 2) _ t at h
    exact h.congr_deriv (by ring)
  have hnum : HasDerivAt (fun s : ℝ => 1 + 3 * s - 3 * s ^ 2 - s ^ 3)
      (3 - 6 * t - 3 * t ^ 2) t := by
    have h := h2.sub (hasDerivAt_pow 3 t)
    change HasDerivAt (fun s : ℝ => 1 + 3 * s - 3 * s ^ 2 - s ^ 3) _ t at h
    exact h.congr_deriv (by ring)
  refine (hnum.div (hasDerivAt_one_add_sq_sq t) (pow_ne_zero 2 (denom_pos t).ne')).congr_deriv ?_
  dsimp [wP']; have := (denom_pos t).ne'; field_simp; ring

theorem hasDerivAt_wQ (t : ℝ) : HasDerivAt wQ (wQ' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -1 + 3 * s) 3 t :=
    (((hasDerivAt_id t).const_mul 3).const_add (-1)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => -1 + 3 * s + 3 * s ^ 2) (3 + 6 * t) t := by
    have h := h1.add ((hasDerivAt_pow 2 t).const_mul 3)
    change HasDerivAt (fun s : ℝ => -1 + 3 * s + 3 * s ^ 2) _ t at h
    exact h.congr_deriv (by ring)
  have hnum : HasDerivAt (fun s : ℝ => -1 + 3 * s + 3 * s ^ 2 - s ^ 3)
      (3 + 6 * t - 3 * t ^ 2) t := by
    have h := h2.sub (hasDerivAt_pow 3 t)
    change HasDerivAt (fun s : ℝ => -1 + 3 * s + 3 * s ^ 2 - s ^ 3) _ t at h
    exact h.congr_deriv (by ring)
  refine (hnum.div (hasDerivAt_one_add_sq_sq t) (pow_ne_zero 2 (denom_pos t).ne')).congr_deriv ?_
  dsimp [wQ']; have := (denom_pos t).ne'; field_simp; ring

/-- Exact scalar divergence potential of `whitneyRad n σ`:
`flowPot (JAmb n) (whitneyRad n σ) y = σ * n * (n + 2) * (‖y‖⁴ - 1) / (1 + ‖y‖⁴)`. -/
theorem flowPot_whitneyRad {n : ℕ} {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    flowPot (JAmb n) (whitneyRad n σ) y =
      σ * (n : ℝ) * ((n : ℝ) + 2) * (⟪y, y⟫ ^ 2 - 1) / (1 + ⟪y, y⟫ ^ 2) := by
  set t : ℝ := ⟪y, y⟫
  have hd_ne : (2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero two_ne_zero (denom_pos t).ne'
  have horth := orthog_whitneyRadDeriv hσ y
  unfold flowPot trOf
  simp_rw [ginvOf_proj_of_orthogonal horth (fun _ => hd_ne)]
  let cJH : ℝ := -(σ * ((n : ℝ) + 2))
  have heqJH : (fun z => JAmb n (meanCurv (whitneyRad n σ) z)) =
      fun z => cJH • ((inlAmb n) (radVec wP z) + (inrAmb n) (radVec (fun s => σ * wQ s) z)) := by
    funext z; rw [JAmb_meanCurv_whitneyRad hσ]; rfl
  have hd_sum : HasFDerivAt
      (fun z => (inlAmb n) (radVec wP z) + (inrAmb n) (radVec (fun s => σ * wQ s) z))
      ((inlAmb n).comp (radVecDeriv wP wP' y) +
        (inrAmb n).comp (radVecDeriv (fun s => σ * wQ s) (fun s => σ * wQ' s) y)) y :=
    ((inlAmb n).hasFDerivAt.comp y (hasFDerivAt_radVec hasDerivAt_wP y)).add
      ((inrAmb n).hasFDerivAt.comp y
        (hasFDerivAt_radVec (fun s => (hasDerivAt_wQ s).const_mul σ) y))
  have hdJH : HasFDerivAt (fun z => JAmb n (meanCurv (whitneyRad n σ) z))
      (cJH • ((inlAmb n).comp (radVecDeriv wP wP' y) +
        (inrAmb n).comp (radVecDeriv (fun s => σ * wQ s) (fun s => σ * wQ' s) y))) y := by
    rw [heqJH]
    exact hd_sum.const_smul cJH
  rw [hdJH.fderiv, fderiv_whitneyRad]
  have hsum_sq : ∑ i : Fin n, (y i) ^ 2 = t := by
    simp only [t, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i : Fin n,
      ⟪(cJH • ((inlAmb n).comp (radVecDeriv wP wP' y) +
          (inrAmb n).comp (radVecDeriv (fun s => σ * wQ s) (fun s => σ * wQ' s) y))) (eCoord i),
        whitneyRadDeriv n σ y ((2 / (1 + t ^ 2))⁻¹ • eCoord i)⟫ =
      cJH * (2 / (1 + t ^ 2))⁻¹ *
        ((wP t * wA t + σ ^ 2 * wQ t * wB t) +
          (2 * wP t * wA' t + 2 * wP' t * wA t + 4 * t * wP' t * wA' t +
            σ ^ 2 * (2 * wQ t * wB' t + 2 * wQ' t * wB t + 4 * t * wQ' t * wB' t)) *
            (y i) ^ 2) := by
    intro i
    rw [map_smul, real_inner_smul_right, smul_apply, real_inner_smul_left,
      whitneyRadDeriv_apply]
    have hL : (((inlAmb n).comp (radVecDeriv wP wP' y) +
        (inrAmb n).comp (radVecDeriv (fun s => σ * wQ s) (fun s => σ * wQ' s) y))) (eCoord i) =
        ambPair (wP t • eCoord i + (2 * wP' t * ⟪y, eCoord i⟫) • y)
          ((σ * wQ t) • eCoord i + (2 * (σ * wQ' t) * ⟪y, eCoord i⟫) • y) := by
      simp [ambPair, radVecDeriv_apply, t]
    rw [hL, inner_ambPair]
    have hyi : ⟪y, (eCoord i : Ek n)⟫ = y i := inner_right_eCoord y i
    have hyi' : ⟪(eCoord i : Ek n), y⟫ = y i := inner_left_eCoord i y
    have hee : ⟪(eCoord i : Ek n), eCoord i⟫ = 1 := by rw [inner_eCoord]; simp
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hyi, hyi', hee]
    dsimp only [t]
    ring
  have hsum_all : ∑ i : Fin n,
      cJH * (2 / (1 + t ^ 2))⁻¹ *
        ((wP t * wA t + σ ^ 2 * wQ t * wB t) +
          (2 * wP t * wA' t + 2 * wP' t * wA t + 4 * t * wP' t * wA' t +
            σ ^ 2 * (2 * wQ t * wB' t + 2 * wQ' t * wB t + 4 * t * wQ' t * wB' t)) *
            (y i) ^ 2) =
      cJH * (2 / (1 + t ^ 2))⁻¹ *
        ((n : ℝ) * (wP t * wA t + σ ^ 2 * wQ t * wB t) +
          (2 * wP t * wA' t + 2 * wP' t * wA t + 4 * t * wP' t * wA' t +
            σ ^ 2 * (2 * wQ t * wB' t + 2 * wQ' t * wB t + 4 * t * wQ' t * wB' t)) * t) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_sq]
  rw [Finset.sum_congr rfl fun i _ => hterm i, hsum_all, hσ]
  have hd : 1 + t ^ 2 ≠ 0 := (denom_pos t).ne'
  dsimp [cJH, wA, wA', wB, wB', wP, wP', wQ, wQ']
  field_simp
  ring

/-- **General `n`-Dimensional Stereographic Radial Whitney Shrinker Theorem (`σ² = 1`):** -/
theorem whitneyRad_lagImmersion_and_shrinker (n : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) (y : Ek n) :
    Function.Injective (fderiv ℝ (whitneyRad n σ) y) ∧
    (∀ a b : Ek n,
      ⟪JAmb n (fderiv ℝ (whitneyRad n σ) y a), fderiv ℝ (whitneyRad n σ) y b⟫ = 0) ∧
    flowVel (JAmb n) (whitneyRad n σ) y =
      -(2 * (n : ℝ) * ((n : ℝ) + 2)) •
        perpOf (fderiv ℝ (whitneyRad n σ) y) (whitneyRad n σ y) := by
  refine ⟨injective_fderiv_whitneyRad hσ y, fun a b => ?_, ?_⟩
  · simp [fderiv_whitneyRad, lagrangian_whitneyRadDeriv]
  · set t : ℝ := ⟪y, y⟫
    have hd_ne : (2 / (1 + t ^ 2) : ℝ) ≠ 0 := div_ne_zero two_ne_zero (denom_pos t).ne'
    have horth := orthog_whitneyRadDeriv hσ y
    have heqPot : flowPot (JAmb n) (whitneyRad n σ) =
        fun z => σ * (n : ℝ) * ((n : ℝ) + 2) * ((⟪z, z⟫ ^ 2 - 1) / (1 + ⟪z, z⟫ ^ 2)) := by
      funext z; rw [flowPot_whitneyRad hσ]; ring
    have hquot : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ => (r ^ 2 - 1) / (1 + r ^ 2)) (4 * s / (1 + s ^ 2) ^ 2) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * s) s :=
        ((hasDerivAt_pow 2 s).sub_const 1).congr_deriv (by ring)
      refine (h1.div (hasDerivAt_one_add_sq s) (denom_pos s).ne').congr_deriv ?_
      have := (denom_pos s).ne'; field_simp; ring
    have hdPot : HasFDerivAt (flowPot (JAmb n) (whitneyRad n σ))
        (((8 * σ * (n : ℝ) * ((n : ℝ) + 2) * t) / (1 + t ^ 2) ^ 2) • innerSL ℝ y) y := by
      rw [heqPot]
      refine (HasDerivAt.comp_hasFDerivAt (f := fun z : Ek n => ⟪z, z⟫) y
        ((hquot t).const_mul (σ * (n : ℝ) * ((n : ℝ) + 2)))
        (hasFDerivAt_inner_self y)).congr_fderiv ?_
      ext v; simp [t]; field_simp; ring
    rw [perpOf_whitneyRad hσ]
    unfold flowVel
    rw [hdPot.fderiv, ginvOf_apply_of_orthogonal horth (fun _ => hd_ne)]
    have hvec : ∑ i : Fin n,
        ((2 / (1 + t ^ 2))⁻¹ *
          ((((8 * σ * (n : ℝ) * ((n : ℝ) + 2) * t) / (1 + t ^ 2) ^ 2) • innerSL ℝ y) (eCoord i))) •
          (eCoord i : Ek n) =
        ((4 * σ * (n : ℝ) * ((n : ℝ) + 2) * t) / (1 + t ^ 2)) • y := by
      conv_rhs => rw [← sum_projCoord_smul y]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hyi : ⟪y, (eCoord i : Ek n)⟫ = y i := inner_right_eCoord y i
      simp only [smul_apply, innerSL_apply_apply, hyi, projCoord,
        PiLp.proj_apply, smul_smul, smul_eq_mul]
      congr 1
      have := (denom_pos t).ne'; field_simp; ring
    rw [hvec, fderiv_whitneyRad, map_smul, map_smul, smul_smul]
    congr 1
    ring

/-! ## 3. Orthogonal 2-Curve Product Shrinker `prodCurve γ₁ γ₂ : E2 → Amb 2` -/

/-- Coordinate projection `y ↦ y i • e₀` from `E2` onto `Ek 1`. -/
def coordToEk1 (i : Fin 2) : E2 →L[ℝ] Ek 1 :=
  (projCoord i).smulRight (eCoord 0)

@[simp] theorem coordToEk1_eCoord (i j : Fin 2) :
    coordToEk1 i (eCoord j) = if i = j then eCoord 0 else 0 := by
  ext m
  fin_cases m
  simp only [coordToEk1, ContinuousLinearMap.smulRight_apply, projCoord, PiLp.proj_apply,
    eCoord_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Orthogonal isometric embedding of `Amb 1` into factor `m : Fin 2` of `Amb 2`. -/
def embAmb1Lin (m : Fin 2) : Amb 1 →ₗ[ℝ] Amb 2 where
  toFun w := WithLp.toLp 2 (Sum.elim
    (fun j => if j = m then w (Sum.inl 0) else 0)
    (fun j => if j = m then w (Sum.inr 0) else 0))
  map_add' a b := by
    ext s; cases s with
    | inl j => by_cases h : j = m <;> simp [h]
    | inr j => by_cases h : j = m <;> simp [h]
  map_smul' c a := by
    ext s; cases s with
    | inl j => by_cases h : j = m <;> simp [h]
    | inr j => by_cases h : j = m <;> simp [h]

def embAmb1 (m : Fin 2) : Amb 1 →L[ℝ] Amb 2 := (embAmb1Lin m).toContinuousLinearMap

theorem JAmb_embAmb1 (m : Fin 2) (w : Amb 1) :
    JAmb 2 (embAmb1 m w) = embAmb1 m (JAmb 1 w) := by
  ext s; cases s with
  | inl j => by_cases h : j = m <;> simp [embAmb1, embAmb1Lin, h]
  | inr j => by_cases h : j = m <;> simp [embAmb1, embAmb1Lin, h]

theorem inner_embAmb1 (m₁ m₂ : Fin 2) (w₁ w₂ : Amb 1) :
    ⟪embAmb1 m₁ w₁, embAmb1 m₂ w₂⟫ = if m₁ = m₂ then ⟪w₁, w₂⟫ else 0 := by
  unfold embAmb1 embAmb1Lin
  fin_cases m₁ <;> fin_cases m₂ <;>
    simp [PiLp.inner_apply, Fintype.sum_sum_type]

/-- Cartesian product `E2 → Amb 2` of two curves `γ₁, γ₂ : Ek 1 → Amb 1`. -/
def prodCurve (γ₁ γ₂ : Ek 1 → Amb 1) (y : E2) : Amb 2 :=
  embAmb1 0 (γ₁ (coordToEk1 0 y)) + embAmb1 1 (γ₂ (coordToEk1 1 y))

section GeneralProdCurve

variable {γ₁ γ₂ : Ek 1 → Amb 1} {d₁ d₂ : Ek 1 → ℝ}

theorem contDiff_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) :
    ContDiff ℝ ∞ (prodCurve γ₁ γ₂) :=
  (((embAmb1 0).contDiff.comp h₁).comp (coordToEk1 0).contDiff).add
    (((embAmb1 1).contDiff.comp h₂).comp (coordToEk1 1).contDiff)

theorem fderiv_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) (y : E2) :
    fderiv ℝ (prodCurve γ₁ γ₂) y =
      ((embAmb1 0).comp (fderiv ℝ γ₁ (coordToEk1 0 y))).comp (coordToEk1 0) +
        ((embAmb1 1).comp (fderiv ℝ γ₂ (coordToEk1 1 y))).comp (coordToEk1 1) := by
  have hd1 := ((embAmb1 0).hasFDerivAt.comp (coordToEk1 0 y)
    (h₁.differentiable (by simp) _).hasFDerivAt).comp y (coordToEk1 0).hasFDerivAt
  have hd2 := ((embAmb1 1).hasFDerivAt.comp (coordToEk1 1 y)
    (h₂.differentiable (by simp) _).hasFDerivAt).comp y (coordToEk1 1).hasFDerivAt
  exact (hd1.add hd2).fderiv

theorem fderiv_prodCurve_e0 (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) (y : E2) :
    fderiv ℝ (prodCurve γ₁ γ₂) y (eCoord 0) =
      embAmb1 0 (fderiv ℝ γ₁ (coordToEk1 0 y) (eCoord 0)) := by
  simp [fderiv_prodCurve h₁ h₂]

theorem fderiv_prodCurve_e1 (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) (y : E2) :
    fderiv ℝ (prodCurve γ₁ γ₂) y (eCoord 1) =
      embAmb1 1 (fderiv ℝ γ₂ (coordToEk1 1 y) (eCoord 0)) := by
  simp [fderiv_prodCurve h₁ h₂]

theorem orthog_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₁ u (eCoord i), fderiv ℝ γ₁ u (eCoord j)⟫ = if i = j then d₁ u else 0)
    (ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₂ u (eCoord i), fderiv ℝ γ₂ u (eCoord j)⟫ = if i = j then d₂ u else 0)
    (y : E2) (i j : Fin 2) :
    ⟪fderiv ℝ (prodCurve γ₁ γ₂) y (eCoord i), fderiv ℝ (prodCurve γ₁ γ₂) y (eCoord j)⟫ =
      if i = j then (![d₁ (coordToEk1 0 y), d₂ (coordToEk1 1 y)] : Fin 2 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, fderiv_prodCurve_e0 h₁ h₂, inner_embAmb1, ite_true,
      Matrix.cons_val_zero]
    simpa using ho₁ (coordToEk1 0 y) 0 0
  · simp [fderiv_prodCurve_e0 h₁ h₂, fderiv_prodCurve_e1 h₁ h₂, inner_embAmb1]
  · simp [fderiv_prodCurve_e0 h₁ h₂, fderiv_prodCurve_e1 h₁ h₂, inner_embAmb1]
  · simp only [Fin.mk_one, fderiv_prodCurve_e1 h₁ h₂, inner_embAmb1, ite_true,
      Matrix.cons_val_one]
    simpa using ho₂ (coordToEk1 1 y) 0 0

theorem perpOf_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₁ u (eCoord i), fderiv ℝ γ₁ u (eCoord j)⟫ = if i = j then d₁ u else 0)
    (ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₂ u (eCoord i), fderiv ℝ γ₂ u (eCoord j)⟫ = if i = j then d₂ u else 0)
    (hd₁ : ∀ u, d₁ u ≠ 0) (hd₂ : ∀ u, d₂ u ≠ 0) (y : E2) (w₁ w₂ : Amb 1) :
    perpOf (fderiv ℝ (prodCurve γ₁ γ₂) y) (embAmb1 0 w₁ + embAmb1 1 w₂) =
      embAmb1 0 (perpOf (fderiv ℝ γ₁ (coordToEk1 0 y)) w₁) +
        embAmb1 1 (perpOf (fderiv ℝ γ₂ (coordToEk1 1 y)) w₂) := by
  have hd_ne : ∀ i : Fin 2, (![d₁ (coordToEk1 0 y), d₂ (coordToEk1 1 y)] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i
    · exact hd₁ _
    · exact hd₂ _
  rw [perpOf_of_orthogonal (orthog_prodCurve h₁ h₂ ho₁ ho₂ y) hd_ne,
    perpOf_of_orthogonal (ho₁ (coordToEk1 0 y)) (fun _ => hd₁ _),
    perpOf_of_orthogonal (ho₂ (coordToEk1 1 y)) (fun _ => hd₂ _)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, fderiv_prodCurve_e0 h₁ h₂,
    fderiv_prodCurve_e1 h₁ h₂, inner_add_left, inner_embAmb1, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_true, Fin.isValue, map_sub, map_smul]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h01, h10, ite_false, add_zero, zero_add]
  abel

theorem meanCurv_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₁ u (eCoord i), fderiv ℝ γ₁ u (eCoord j)⟫ = if i = j then d₁ u else 0)
    (ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₂ u (eCoord i), fderiv ℝ γ₂ u (eCoord j)⟫ = if i = j then d₂ u else 0)
    (hd₁ : ∀ u, d₁ u ≠ 0) (hd₂ : ∀ u, d₂ u ≠ 0) (y : E2) :
    meanCurv (prodCurve γ₁ γ₂) y =
      embAmb1 0 (meanCurv γ₁ (coordToEk1 0 y)) + embAmb1 1 (meanCurv γ₂ (coordToEk1 1 y)) := by
  have hcX := contDiff_prodCurve h₁ h₂
  let y₀ := coordToEk1 0 y
  let y₁ := coordToEk1 1 y
  have hd_ne : ∀ i : Fin 2, (![d₁ y₀, d₂ y₁] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i
    · exact hd₁ _
    · exact hd₂ _
  have hdd0 : fderiv ℝ (fderiv ℝ (prodCurve γ₁ γ₂)) y (eCoord 0) (eCoord 0) =
      embAmb1 0 (fderiv ℝ (fderiv ℝ γ₁) y₀ (eCoord 0) (eCoord 0)) := by
    rw [fderiv_fderiv_apply isOpen_univ hcX.contDiffOn (mem_univ y),
      fderiv_fderiv_apply isOpen_univ h₁.contDiffOn (mem_univ y₀)]
    have heq0 : (fun w => fderiv ℝ (prodCurve γ₁ γ₂) w (eCoord 0)) =
        ((embAmb1 0) ∘ (fun u => fderiv ℝ γ₁ u (eCoord 0))) ∘ coordToEk1 0 := by
      funext w; exact fderiv_prodCurve_e0 h₁ h₂ w
    rw [heq0]
    have hd_in : DifferentiableAt ℝ (fun u => fderiv ℝ γ₁ u (eCoord 0)) y₀ :=
      (((h₁.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).differentiable (by simp)) y₀
    have hc := (((embAmb1 0).hasFDerivAt.comp y₀ hd_in.hasFDerivAt).comp y
      (coordToEk1 0).hasFDerivAt).fderiv
    have := congrArg (fun L : E2 →L[ℝ] Amb 2 => L (eCoord 0)) hc
    simpa [y₀] using this
  have hdd1 : fderiv ℝ (fderiv ℝ (prodCurve γ₁ γ₂)) y (eCoord 1) (eCoord 1) =
      embAmb1 1 (fderiv ℝ (fderiv ℝ γ₂) y₁ (eCoord 0) (eCoord 0)) := by
    rw [fderiv_fderiv_apply isOpen_univ hcX.contDiffOn (mem_univ y),
      fderiv_fderiv_apply isOpen_univ h₂.contDiffOn (mem_univ y₁)]
    have heq1 : (fun w => fderiv ℝ (prodCurve γ₁ γ₂) w (eCoord 1)) =
        ((embAmb1 1) ∘ (fun u => fderiv ℝ γ₂ u (eCoord 0))) ∘ coordToEk1 1 := by
      funext w; exact fderiv_prodCurve_e1 h₁ h₂ w
    rw [heq1]
    have hd_in : DifferentiableAt ℝ (fun u => fderiv ℝ γ₂ u (eCoord 0)) y₁ :=
      (((h₂.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).differentiable (by simp)) y₁
    have hc := (((embAmb1 1).hasFDerivAt.comp y₁ hd_in.hasFDerivAt).comp y
      (coordToEk1 1).hasFDerivAt).fderiv
    have := congrArg (fun L : E2 →L[ℝ] Amb 2 => L (eCoord 1)) hc
    simpa [y₁] using this
  unfold meanCurv HOf trOf
  simp_rw [ginvOf_proj_of_orthogonal (orthog_prodCurve h₁ h₂ ho₁ ho₂ y) hd_ne,
    ginvOf_proj_of_orthogonal (ho₁ (coordToEk1 0 y)) (fun _ => hd₁ _),
    ginvOf_proj_of_orthogonal (ho₂ (coordToEk1 1 y)) (fun _ => hd₂ _)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, perpOf_smul,
    hdd0, hdd1, map_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp0 := perpOf_prodCurve h₁ h₂ ho₁ ho₂ hd₁ hd₂ y
    (fderiv ℝ (fderiv ℝ γ₁) y₀ (eCoord 0) (eCoord 0)) 0
  have hp1 := perpOf_prodCurve h₁ h₂ ho₁ ho₂ hd₁ hd₂ y
    0 (fderiv ℝ (fderiv ℝ γ₂) y₁ (eCoord 0) (eCoord 0))
  have hz1 : perpOf (fderiv ℝ γ₁ (coordToEk1 0 y)) 0 = 0 := by simp [perpOf]
  have hz2 : perpOf (fderiv ℝ γ₂ (coordToEk1 1 y)) 0 = 0 := by simp [perpOf]
  simp only [hz1, hz2, map_zero, add_zero, zero_add] at hp0 hp1
  rw [hp0, hp1]

theorem flowPot_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₁ u (eCoord i), fderiv ℝ γ₁ u (eCoord j)⟫ = if i = j then d₁ u else 0)
    (ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₂ u (eCoord i), fderiv ℝ γ₂ u (eCoord j)⟫ = if i = j then d₂ u else 0)
    (hd₁ : ∀ u, d₁ u ≠ 0) (hd₂ : ∀ u, d₂ u ≠ 0) (y : E2) :
    flowPot (JAmb 2) (prodCurve γ₁ γ₂) y =
      flowPot (JAmb 1) γ₁ (coordToEk1 0 y) + flowPot (JAmb 1) γ₂ (coordToEk1 1 y) := by
  let y₀ := coordToEk1 0 y
  let y₁ := coordToEk1 1 y
  have hinj₁ : ∀ u, Function.Injective (fderiv ℝ γ₁ u) :=
    fun u => injective_of_orthogonal (ho₁ u) (fun _ => hd₁ u)
  have hinj₂ : ∀ u, Function.Injective (fderiv ℝ γ₂ u) :=
    fun u => injective_of_orthogonal (ho₂ u) (fun _ => hd₂ u)
  have hd_ne : ∀ i : Fin 2, (![d₁ y₀, d₂ y₁] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i
    · exact hd₁ _
    · exact hd₂ _
  have heqJH : (fun w => JAmb 2 (meanCurv (prodCurve γ₁ γ₂) w)) =
      fun w => embAmb1 0 (JAmb 1 (meanCurv γ₁ (coordToEk1 0 w))) +
        embAmb1 1 (JAmb 1 (meanCurv γ₂ (coordToEk1 1 w))) := by
    funext w
    rw [meanCurv_prodCurve h₁ h₂ ho₁ ho₂ hd₁ hd₂, map_add, JAmb_embAmb1, JAmb_embAmb1]
  have hdJH₁ : DifferentiableAt ℝ (fun u => JAmb 1 (meanCurv γ₁ u)) y₀ :=
    ((JAmb 1).contDiff.contDiffAt.comp y₀
      ((contDiffOn_meanCurv isOpen_univ h₁.contDiffOn (fun u _ => hinj₁ u)).contDiffAt
        (isOpen_univ.mem_nhds (mem_univ y₀)))).differentiableAt (by simp)
  have hdJH₂ : DifferentiableAt ℝ (fun u => JAmb 1 (meanCurv γ₂ u)) y₁ :=
    ((JAmb 1).contDiff.contDiffAt.comp y₁
      ((contDiffOn_meanCurv isOpen_univ h₂.contDiffOn (fun u _ => hinj₂ u)).contDiffAt
        (isOpen_univ.mem_nhds (mem_univ y₁)))).differentiableAt (by simp)
  have hdJHX : fderiv ℝ (fun w => JAmb 2 (meanCurv (prodCurve γ₁ γ₂) w)) y =
      ((embAmb1 0).comp (fderiv ℝ (fun u => JAmb 1 (meanCurv γ₁ u)) y₀)).comp (coordToEk1 0) +
        ((embAmb1 1).comp (fderiv ℝ (fun u => JAmb 1 (meanCurv γ₂ u)) y₁)).comp (coordToEk1 1) := by
    rw [heqJH]
    exact ((((embAmb1 0).hasFDerivAt.comp y₀ hdJH₁.hasFDerivAt).comp y
      (coordToEk1 0).hasFDerivAt).add
      (((embAmb1 1).hasFDerivAt.comp y₁ hdJH₂.hasFDerivAt).comp y
        (coordToEk1 1).hasFDerivAt)).fderiv
  unfold flowPot trOf
  rw [hdJHX]
  simp_rw [ginvOf_proj_of_orthogonal (orthog_prodCurve h₁ h₂ ho₁ ho₂ y) hd_ne,
    ginvOf_proj_of_orthogonal (ho₁ (coordToEk1 0 y)) (fun _ => hd₁ _),
    ginvOf_proj_of_orthogonal (ho₂ (coordToEk1 1 y)) (fun _ => hd₂ _)]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, add_apply, ContinuousLinearMap.comp_apply,
    coordToEk1_eCoord, ite_true, Fin.isValue, map_smul, fderiv_prodCurve_e0 h₁ h₂,
    fderiv_prodCurve_e1 h₁ h₂, inner_add_left, inner_embAmb1, real_inner_smul_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp [h01, h10, y₀, y₁]

theorem flowVel_prodCurve (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₁ u (eCoord i), fderiv ℝ γ₁ u (eCoord j)⟫ = if i = j then d₁ u else 0)
    (ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ γ₂ u (eCoord i), fderiv ℝ γ₂ u (eCoord j)⟫ = if i = j then d₂ u else 0)
    (hd₁ : ∀ u, d₁ u ≠ 0) (hd₂ : ∀ u, d₂ u ≠ 0) (y : E2) :
    flowVel (JAmb 2) (prodCurve γ₁ γ₂) y =
      embAmb1 0 (flowVel (JAmb 1) γ₁ (coordToEk1 0 y)) +
        embAmb1 1 (flowVel (JAmb 1) γ₂ (coordToEk1 1 y)) := by
  let y₀ := coordToEk1 0 y
  let y₁ := coordToEk1 1 y
  have hinj₁ : ∀ u, Function.Injective (fderiv ℝ γ₁ u) :=
    fun u => injective_of_orthogonal (ho₁ u) (fun _ => hd₁ u)
  have hinj₂ : ∀ u, Function.Injective (fderiv ℝ γ₂ u) :=
    fun u => injective_of_orthogonal (ho₂ u) (fun _ => hd₂ u)
  have hd_ne : ∀ i : Fin 2, (![d₁ y₀, d₂ y₁] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i
    · exact hd₁ _
    · exact hd₂ _
  have hdPot₁ : DifferentiableAt ℝ (flowPot (JAmb 1) γ₁) y₀ :=
    ((contDiffOn_flowPot (JAmb 1) isOpen_univ h₁.contDiffOn
      (fun u _ => hinj₁ u)).contDiffAt (isOpen_univ.mem_nhds (mem_univ y₀))).differentiableAt
      (by simp)
  have hdPot₂ : DifferentiableAt ℝ (flowPot (JAmb 1) γ₂) y₁ :=
    ((contDiffOn_flowPot (JAmb 1) isOpen_univ h₂.contDiffOn
      (fun u _ => hinj₂ u)).contDiffAt (isOpen_univ.mem_nhds (mem_univ y₁))).differentiableAt
      (by simp)
  have heqPot : flowPot (JAmb 2) (prodCurve γ₁ γ₂) =
      fun w => flowPot (JAmb 1) γ₁ (coordToEk1 0 w) + flowPot (JAmb 1) γ₂ (coordToEk1 1 w) :=
    funext (flowPot_prodCurve h₁ h₂ ho₁ ho₂ hd₁ hd₂)
  have hdPotX : fderiv ℝ (flowPot (JAmb 2) (prodCurve γ₁ γ₂)) y =
      (fderiv ℝ (flowPot (JAmb 1) γ₁) y₀).comp (coordToEk1 0) +
        (fderiv ℝ (flowPot (JAmb 1) γ₂) y₁).comp (coordToEk1 1) := by
    rw [heqPot]
    exact ((hdPot₁.hasFDerivAt.comp y (coordToEk1 0).hasFDerivAt).add
      (hdPot₂.hasFDerivAt.comp y (coordToEk1 1).hasFDerivAt)).fderiv
  unfold flowVel
  rw [hdPotX, ginvOf_apply_of_orthogonal (orthog_prodCurve h₁ h₂ ho₁ ho₂ y) hd_ne,
    ginvOf_apply_of_orthogonal (ho₁ y₀) (fun _ => hd₁ y₀),
    ginvOf_apply_of_orthogonal (ho₂ y₁) (fun _ => hd₂ y₁)]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp [Fin.sum_univ_two, h01, h10, fderiv_prodCurve_e0 h₁ h₂,
    fderiv_prodCurve_e1 h₁ h₂, JAmb_embAmb1, y₀, y₁]

end GeneralProdCurve

/-- **Product of Two 1D Whitney Curves `W_{1, σ₁} × W_{1, σ₂}` Is a `c = 6` Shrinker on `E2`:** -/
theorem prodWhitney1_lagImmersion_and_shrinker {σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (y : E2) :
    let X := prodCurve (whitneyRad 1 σ₁) (whitneyRad 1 σ₂)
    Function.Injective (fderiv ℝ X y) ∧
    (∀ a b : E2, ⟪JAmb 2 (fderiv ℝ X y a), fderiv ℝ X y b⟫ = 0) ∧
    flowVel (JAmb 2) X y = (-6 : ℝ) • perpOf (fderiv ℝ X y) (X y) := by
  have hc₁ := contDiff_whitneyRad 1 σ₁
  have hc₂ := contDiff_whitneyRad 1 σ₂
  have ho₁ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ (whitneyRad 1 σ₁) u (eCoord i), fderiv ℝ (whitneyRad 1 σ₁) u (eCoord j)⟫ =
        if i = j then 2 / (1 + ⟪u, u⟫ ^ 2) else 0 :=
    fun u => orthog_whitneyRadDeriv hσ₁ u
  have ho₂ : ∀ u : Ek 1, ∀ i j : Fin 1,
      ⟪fderiv ℝ (whitneyRad 1 σ₂) u (eCoord i), fderiv ℝ (whitneyRad 1 σ₂) u (eCoord j)⟫ =
        if i = j then 2 / (1 + ⟪u, u⟫ ^ 2) else 0 :=
    fun u => orthog_whitneyRadDeriv hσ₂ u
  have hd : ∀ u : Ek 1, (2 / (1 + ⟪u, u⟫ ^ 2) : ℝ) ≠ 0 :=
    fun u => div_ne_zero two_ne_zero (denom_pos ⟪u, u⟫).ne'
  have hd_pair : ∀ i : Fin 2,
      (![2 / (1 + ⟪coordToEk1 0 y, coordToEk1 0 y⟫ ^ 2),
         2 / (1 + ⟪coordToEk1 1 y, coordToEk1 1 y⟫ ^ 2)] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> exact hd _
  refine ⟨injective_of_orthogonal (orthog_prodCurve hc₁ hc₂ ho₁ ho₂ y) hd_pair, fun a b => ?_, ?_⟩
  · rw [fderiv_prodCurve hc₁ hc₂]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, JAmb_embAmb1,
      inner_add_left, inner_add_right, inner_embAmb1, ite_true, h01, h10, ite_false,
      add_zero, zero_add]
    rw [(whitneyRad_lagImmersion_and_shrinker 1 hσ₁ (coordToEk1 0 y)).2.1,
      (whitneyRad_lagImmersion_and_shrinker 1 hσ₂ (coordToEk1 1 y)).2.1, add_zero]
  · rw [flowVel_prodCurve hc₁ hc₂ ho₁ ho₂ hd hd,
      (whitneyRad_lagImmersion_and_shrinker 1 hσ₁ (coordToEk1 0 y)).2.2,
      (whitneyRad_lagImmersion_and_shrinker 1 hσ₂ (coordToEk1 1 y)).2.2]
    have hc6 : -(2 * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) = (-6 : ℝ) := by norm_num
    rw [hc6]
    change _ = (-6 : ℝ) • perpOf (fderiv ℝ (prodCurve (whitneyRad 1 σ₁) (whitneyRad 1 σ₂)) y)
      (embAmb1 0 (whitneyRad 1 σ₁ (coordToEk1 0 y)) +
        embAmb1 1 (whitneyRad 1 σ₂ (coordToEk1 1 y)))
    rw [perpOf_prodCurve hc₁ hc₂ ho₁ ho₂ hd hd, smul_add, map_smul, map_smul]

/-! ## 4. Closed Oriented Genus-`0` Surface (`S²`) and `c = 16` Whitney Sphere Shrinker -/

/-- Level-set polynomial `Φ₀(x, y, z) = z² - (1 - (x² + y²))` defining the unit sphere `S² ⊂ ℝ³`. -/
def spherePhi (p : E3) : ℝ := p 2 ^ 2 - (1 - (p 0 ^ 2 + p 1 ^ 2))

abbrev SphereSurface : Type := RegularSurface spherePhi

theorem contDiff_spherePhi : ContDiff ℝ ∞ spherePhi := by
  unfold spherePhi
  have h0 : ContDiff ℝ ∞ (fun p : E3 => p 0) := (projCoord 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : E3 => p 1) := (projCoord 1).contDiff
  have h2 : ContDiff ℝ ∞ (fun p : E3 => p 2) := (projCoord 2).contDiff
  exact (h2.pow 2).sub (contDiff_const.sub ((h0.pow 2).add (h1.pow 2)))

theorem grad3_spherePhi (p : E3) :
    grad3 spherePhi p = vec3 (2 * p 0) (2 * p 1) (2 * p 2) := by
  have hd : HasFDerivAt spherePhi
      ((2 * p 0) • projCoord 0 + (2 * p 1) • projCoord 1 + (2 * p 2) • projCoord 2) p := by
    have heq : spherePhi = fun q : E3 =>
        (projCoord 2 q) ^ 2 - (1 - ((projCoord 0 q) ^ 2 + (projCoord 1 q) ^ 2)) := rfl
    rw [heq]
    have h0 := ((projCoord 0 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have h1 := ((projCoord 1 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have h2 := ((projCoord 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    refine (h2.sub ((hasFDerivAt_const (1 : ℝ) p).sub (h0.add h1))).congr_fderiv ?_
    ext v; simp [pow_one]; ring
  unfold grad3
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [vec3, projCoord]

instance instRegularSurfaceDataSphere : RegularSurfaceData spherePhi where
  smooth := contDiff_spherePhi
  reg p hp := by
    have hnorm : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have := p.2; unfold spherePhi at this; linarith
    have h0 : p.1 0 = 0 := by
      have := congrArg (fun v : E3 => v 0) hp; simp [grad3_spherePhi] at this; exact this
    have h1 : p.1 1 = 0 := by
      have := congrArg (fun v : E3 => v 1) hp; simp [grad3_spherePhi] at this; exact this
    have h2 : p.1 2 = 0 := by
      have := congrArg (fun v : E3 => v 2) hp; simp [grad3_spherePhi] at this; exact this
    rw [h0, h1, h2] at hnorm
    norm_num at hnorm

/-- Stereographic parametrization `φ_σ : E2 → E3` (`σ = ±1`) of `SphereSurface`. -/
def sphereStereoAmb (σ : ℝ) (u : E2) : E3 :=
  let t := ⟪u, u⟫
  vec3 (2 * u 0 / (1 + t)) (2 * u 1 / (1 + t)) (σ * (1 - t) / (1 + t))

theorem one_add_inner_self_pos {k : ℕ} (u : Ek k) : 0 < 1 + ⟪u, u⟫ := by
  rw [real_inner_self_eq_norm_sq]; positivity

theorem contDiff_sphereStereoAmb (σ : ℝ) : ContDiff ℝ ∞ (sphereStereoAmb σ) := by
  have ht : ContDiff ℝ ∞ (fun u : E2 => ⟪u, u⟫) := contDiff_id.inner ℝ contDiff_id
  have hden : ContDiff ℝ ∞ (fun u : E2 => 1 + ⟪u, u⟫) := contDiff_const.add ht
  have hne : ∀ u : E2, 1 + ⟪u, u⟫ ≠ 0 := fun u => (one_add_inner_self_pos u).ne'
  have hu0 : ContDiff ℝ ∞ (fun u : E2 => u 0) := (projCoord 0).contDiff
  have hu1 : ContDiff ℝ ∞ (fun u : E2 => u 1) := (projCoord 1).contDiff
  exact contDiff_vec3
    (((contDiff_const (c := (2 : ℝ))).mul hu0).div hden hne)
    (((contDiff_const (c := (2 : ℝ))).mul hu1).div hden hne)
    (((contDiff_const (c := σ)).mul ((contDiff_const (c := (1 : ℝ))).sub ht)).div hden hne)

theorem spherePhi_sphereStereoAmb {σ : ℝ} (hσ : σ ^ 2 = 1) (u : E2) :
    spherePhi (sphereStereoAmb σ u) = 0 := by
  have ht : ⟪u, u⟫ = u 0 ^ 2 + u 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hd : 1 + ⟪u, u⟫ ≠ 0 := (one_add_inner_self_pos u).ne'
  unfold spherePhi sphereStereoAmb
  simp only [vec3_zero, vec3_one, vec3_two]
  have hcalc : (σ * (1 - ⟪u, u⟫) / (1 + ⟪u, u⟫)) ^ 2 -
      (1 - ((2 * u 0 / (1 + ⟪u, u⟫)) ^ 2 + (2 * u 1 / (1 + ⟪u, u⟫)) ^ 2)) =
      ((σ ^ 2 - 1) * (1 - ⟪u, u⟫) ^ 2 + 4 * (u 0 ^ 2 + u 1 ^ 2 - ⟪u, u⟫)) /
        (1 + ⟪u, u⟫) ^ 2 := by
    field_simp; ring
  rw [hcalc, hσ, ht]; ring

def sphereStereo (σ : ℝ) (hσ : σ ^ 2 = 1) (u : E2) : SphereSurface :=
  ⟨sphereStereoAmb σ u, spherePhi_sphereStereoAmb hσ u⟩

theorem contMDiffOn_sphereStereo (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sphereStereo σ hσ) Set.univ :=
  contMDiffOn_codRestrict_regularSurface
    (contDiff_sphereStereoAmb σ).contMDiff.contMDiffOn
    (spherePhi_sphereStereoAmb hσ)

theorem sphere_covered_by_stereo (p : SphereSurface) :
    ∃ (σ : ℝ) (hσ : σ ^ 2 = 1) (u : E2), sphereStereo σ hσ u = p := by
  have hnorm : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := p.2; unfold spherePhi at this; linarith
  by_cases hz : 0 ≤ p.1 2
  · refine ⟨1, by norm_num, vec2 (p.1 0 / (1 + p.1 2)) (p.1 1 / (1 + p.1 2)), ?_⟩
    have hd : 0 < 1 + p.1 2 := by linarith
    have hd_ne : 1 + p.1 2 ≠ 0 := hd.ne'
    apply Subtype.ext
    have ht : ⟪vec2 (p.1 0 / (1 + p.1 2)) (p.1 1 / (1 + p.1 2)),
        vec2 (p.1 0 / (1 + p.1 2)) (p.1 1 / (1 + p.1 2))⟫ =
        (1 - p.1 2) / (1 + p.1 2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, vec2_zero, vec2_one, RCLike.inner_apply,
        conj_trivial]
      have hxy : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 - p.1 2 ^ 2 := by linarith
      field_simp
      nlinarith
    ext i; fin_cases i
    · simp only [Fin.zero_eta, sphereStereo, sphereStereoAmb, ht, vec3_zero, vec2_zero]
      field_simp; ring
    · simp only [Fin.mk_one, sphereStereo, sphereStereoAmb, ht, vec3_one, vec2_one]
      field_simp; ring
    · simp only [Fin.reduceFinMk, sphereStereo, sphereStereoAmb, ht, vec3_two]
      field_simp; ring
  · have hz' : p.1 2 < 0 := lt_of_not_ge hz
    refine ⟨-1, by norm_num, vec2 (p.1 0 / (1 - p.1 2)) (p.1 1 / (1 - p.1 2)), ?_⟩
    have hd : 0 < 1 - p.1 2 := by linarith
    have hd_ne : 1 - p.1 2 ≠ 0 := hd.ne'
    apply Subtype.ext
    have ht : ⟪vec2 (p.1 0 / (1 - p.1 2)) (p.1 1 / (1 - p.1 2)),
        vec2 (p.1 0 / (1 - p.1 2)) (p.1 1 / (1 - p.1 2))⟫ =
        (1 + p.1 2) / (1 - p.1 2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, vec2_zero, vec2_one, RCLike.inner_apply,
        conj_trivial]
      have hxy : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 - p.1 2 ^ 2 := by linarith
      field_simp
      nlinarith
    ext i; fin_cases i
    · simp only [Fin.zero_eta, sphereStereo, sphereStereoAmb, ht, vec3_zero, vec2_zero]
      field_simp; ring
    · simp only [Fin.mk_one, sphereStereo, sphereStereoAmb, ht, vec3_one, vec2_one]
      field_simp; ring
    · simp only [Fin.reduceFinMk, sphereStereo, sphereStereoAmb, ht, vec3_two]
      field_simp; ring

instance instCompactSpaceSphereSurface : CompactSpace SphereSurface := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed {q : E3 | spherePhi q = 0} :=
    isClosed_eq contDiff_spherePhi.continuous continuous_const
  have hsub : {q : E3 | spherePhi q = 0} ⊆ Metric.closedBall (0 : E3) 1 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    change spherePhi q = 0 at hq
    unfold spherePhi at hq
    have hnorm : ‖q‖ ^ 2 = 1 := by rw [norm_sq_vec3]; linarith
    nlinarith [norm_nonneg q]
  exact isCompact_iff_isCompact_univ.mp
    ((isCompact_closedBall (0 : E3) 1).of_isClosed_subset hclosed hsub)

instance instConnectedSpaceSphereSurface : ConnectedSpace SphereSurface := by
  have h1 : Continuous (sphereStereo 1 (by norm_num)) :=
    continuousOn_univ.mp (contMDiffOn_sphereStereo 1 (by norm_num)).continuousOn
  have h2 : Continuous (sphereStereo (-1) (by norm_num)) :=
    continuousOn_univ.mp (contMDiffOn_sphereStereo (-1) (by norm_num)).continuousOn
  rw [connectedSpace_iff_univ]
  have huniv : (Set.univ : Set SphereSurface) =
      Set.range (sphereStereo 1 (by norm_num)) ∪ Set.range (sphereStereo (-1) (by norm_num)) := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨σ, hσ, u, rfl⟩ := sphere_covered_by_stereo p
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  rw [huniv]
  refine (isConnected_range h1).union ?_ (isConnected_range h2)
  refine ⟨sphereStereo 1 (by norm_num) (vec2 1 0), ⟨vec2 1 0, rfl⟩, ⟨vec2 1 0, ?_⟩⟩
  apply Subtype.ext
  have ht : ‖vec2 1 0‖ ^ 2 = (1 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, vec2_zero, vec2_one]
    norm_num
  ext i; fin_cases i <;> simp [sphereStereo, sphereStereoAmb, ht]

theorem isOrientedManifold_sphereSurface : IsOrientedManifold 2 SphereSurface :=
  isOrientedManifold_regularSurface ⟨sphereStereo 1 (by norm_num) 0⟩

/-- Global ambient-smooth Whitney sphere immersion `W₂^amb(x, y, z) = ((1 - i z)/(1 + z²)) (x, y)`
on `ℝ³` (`1 + z² ≥ 1 > 0` everywhere on `ℝ³`). -/
def W2Amb (q : E3) : Amb 2 :=
  ambPair ((1 / (1 + q 2 ^ 2)) • vec2 (q 0) (q 1))
    ((-q 2 / (1 + q 2 ^ 2)) • vec2 (q 0) (q 1))

def W2Surf (p : SphereSurface) : Amb 2 := W2Amb p.1

theorem contDiff_W2Amb : ContDiff ℝ ∞ W2Amb := by
  have h0 : ContDiff ℝ ∞ (fun q : E3 => q 0) := (projCoord 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun q : E3 => q 1) := (projCoord 1).contDiff
  have h2 : ContDiff ℝ ∞ (fun q : E3 => q 2) := (projCoord 2).contDiff
  have hxy : ContDiff ℝ ∞ (fun q : E3 => vec2 (q 0) (q 1)) := contDiff_vec2 h0 h1
  have hden : ContDiff ℝ ∞ (fun q : E3 => 1 + q 2 ^ 2) := contDiff_const.add (h2.pow 2)
  have hne : ∀ q : E3, 1 + q 2 ^ 2 ≠ 0 := fun q => (denom_pos (q 2)).ne'
  unfold W2Amb ambPair
  exact ((inlAmb 2).contDiff.comp (((contDiff_const (c := (1 : ℝ))).div hden hne).smul hxy)).add
    ((inrAmb 2).contDiff.comp ((h2.neg.div hden hne).smul hxy))

theorem W2Surf_comp_sphereStereo {σ : ℝ} (hσ : σ ^ 2 = 1) (u : E2) :
    W2Surf (sphereStereo σ hσ u) = whitneyRad 2 σ u := by
  set t : ℝ := ⟪u, u⟫
  have hd1 : 1 + t ≠ 0 := (one_add_inner_self_pos u).ne'
  have hd2 : 1 + t ^ 2 ≠ 0 := (denom_pos t).ne'
  have hden_z : 1 + (σ * (1 - t) / (1 + t)) ^ 2 = 2 * (1 + t ^ 2) / (1 + t) ^ 2 := by
    rw [div_pow, mul_pow, hσ]; field_simp; ring
  ext s
  cases s with
  | inl j =>
    fin_cases j
    · simp only [Fin.zero_eta, W2Surf, W2Amb, whitneyRad, radVec, sphereStereo, sphereStereoAmb,
        ambPair_inl, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec3_zero, vec3_two]
      change 1 / (1 + (σ * (1 - t) / (1 + t)) ^ 2) * (2 * u 0 / (1 + t)) = wA t * u 0
      rw [hden_z]; dsimp [wA]; field_simp
    · simp only [Fin.mk_one, W2Surf, W2Amb, whitneyRad, radVec, sphereStereo, sphereStereoAmb,
        ambPair_inl, PiLp.smul_apply, smul_eq_mul, vec2_one, vec3_one, vec3_two]
      change 1 / (1 + (σ * (1 - t) / (1 + t)) ^ 2) * (2 * u 1 / (1 + t)) = wA t * u 1
      rw [hden_z]; dsimp [wA]; field_simp
  | inr j =>
    fin_cases j
    · simp only [Fin.zero_eta, W2Surf, W2Amb, whitneyRad, radVec, sphereStereo, sphereStereoAmb,
        ambPair_inr, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec3_zero, vec3_two]
      change -(σ * (1 - t) / (1 + t)) / (1 + (σ * (1 - t) / (1 + t)) ^ 2) * (2 * u 0 / (1 + t)) =
        σ * wB t * u 0
      rw [hden_z]; dsimp [wB]; field_simp; ring
    · simp only [Fin.mk_one, W2Surf, W2Amb, whitneyRad, radVec, sphereStereo, sphereStereoAmb,
        ambPair_inr, PiLp.smul_apply, smul_eq_mul, vec2_one, vec3_one, vec3_two]
      change -(σ * (1 - t) / (1 + t)) / (1 + (σ * (1 - t) / (1 + t)) ^ 2) * (2 * u 1 / (1 + t)) =
        σ * wB t * u 1
      rw [hden_z]; dsimp [wB]; field_simp; ring

/-- **Unconditional Genus-`0` Whitney Sphere Self-Shrinker Manifold Theorem (`c = 16`):** -/
theorem whitneySphere_manifold_shrinker :
    IsLagImmersionManifold 2 (JAmb 2) W2Surf ∧
      IsShrinkerManifold 2 (JAmb 2) W2Surf 16 := by
  have hFs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Amb 2) ∞ W2Surf :=
    contMDiff_of_ambient isOpen_univ (fun _ => mem_univ _) contDiff_W2Amb.contDiffOn
  apply isLagImmersion_and_isShrinker_of_param hFs
  intro p
  obtain ⟨σ, hσ, u₀, hu₀⟩ := sphere_covered_by_stereo p
  refine ⟨Set.univ, sphereStereo σ hσ, whitneyRad 2 σ, u₀, isOpen_univ, mem_univ u₀, hu₀,
    contMDiffOn_sphereStereo σ hσ, fun y _ => W2Surf_comp_sphereStereo hσ y,
    (contDiff_whitneyRad 2 σ).contDiffOn, ?_, ?_, ?_⟩
  · intro y _; exact (whitneyRad_lagImmersion_and_shrinker 2 hσ y).1
  · intro y _; exact (whitneyRad_lagImmersion_and_shrinker 2 hσ y).2.1
  · intro y _
    have h := (whitneyRad_lagImmersion_and_shrinker 2 hσ y).2.2
    have hc16 : -(2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2)) = (-16 : ℝ) := by norm_num
    rwa [hc16] at h

/-! ## 5. Closed Oriented Genus-`1` Surface (`T²`) and `c = 6` Product Whitney Shrinker -/

/-- Level-set polynomial `Φ₁(x, y, z) = z² - (9 - (x² + y²))((x² + y²) - 1)` defining `T² ⊂ ℝ³`. -/
def torusPhi (p : E3) : ℝ :=
  p 2 ^ 2 - (9 - (p 0 ^ 2 + p 1 ^ 2)) * ((p 0 ^ 2 + p 1 ^ 2) - 1)

abbrev TorusSurface : Type := RegularSurface torusPhi

theorem torusPhi_eq_sq (p : E3) :
    torusPhi p = p 2 ^ 2 + (p 0 ^ 2 + p 1 ^ 2 - 5) ^ 2 - 16 := by
  unfold torusPhi; ring

theorem contDiff_torusPhi : ContDiff ℝ ∞ torusPhi := by
  unfold torusPhi
  have h0 : ContDiff ℝ ∞ (fun p : E3 => p 0) := (projCoord 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : E3 => p 1) := (projCoord 1).contDiff
  have h2 : ContDiff ℝ ∞ (fun p : E3 => p 2) := (projCoord 2).contDiff
  have hr2 := (h0.pow 2).add (h1.pow 2)
  exact (h2.pow 2).sub ((contDiff_const.sub hr2).mul (hr2.sub contDiff_const))

theorem grad3_torusPhi (p : E3) :
    grad3 torusPhi p =
      vec3 (4 * p 0 * (p 0 ^ 2 + p 1 ^ 2 - 5))
        (4 * p 1 * (p 0 ^ 2 + p 1 ^ 2 - 5)) (2 * p 2) := by
  have hd : HasFDerivAt torusPhi
      ((4 * p 0 * (p 0 ^ 2 + p 1 ^ 2 - 5)) • projCoord 0 +
        (4 * p 1 * (p 0 ^ 2 + p 1 ^ 2 - 5)) • projCoord 1 +
        (2 * p 2) • projCoord 2) p := by
    have heq : torusPhi = fun q : E3 =>
        (projCoord 2 q) ^ 2 + ((projCoord 0 q) ^ 2 + (projCoord 1 q) ^ 2 - 5) ^ 2 - 16 := by
      funext q; exact torusPhi_eq_sq q
    rw [heq]
    have h0 := ((projCoord 0 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have h1 := ((projCoord 1 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have h2 := ((projCoord 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
    have hmid := ((h0.add h1).sub_const 5).pow 2
    refine ((h2.add hmid).sub_const 16).congr_fderiv ?_
    ext v; simp [pow_one]; ring
  unfold grad3
  rw [hd.fderiv]
  ext i; fin_cases i <;> simp [vec3, projCoord]

theorem torus_radius_bounds (p : TorusSurface) :
    1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ 9 := by
  have h := p.2
  rw [torusPhi_eq_sq] at h
  have hle : (p.1 0 ^ 2 + p.1 1 ^ 2 - 5) ^ 2 ≤ 4 ^ 2 := by
    nlinarith [sq_nonneg (p.1 2)]
  have habs := sq_le_sq.mp hle
  norm_num at habs
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  constructor <;> linarith

instance instRegularSurfaceDataTorus : RegularSurfaceData torusPhi where
  smooth := contDiff_torusPhi
  reg p hp := by
    have heq := p.2; rw [torusPhi_eq_sq] at heq
    have h0 : 4 * p.1 0 * (p.1 0 ^ 2 + p.1 1 ^ 2 - 5) = 0 := by
      have := congrArg (fun v : E3 => v 0) hp; simpa [grad3_torusPhi] using this
    have h1 : 4 * p.1 1 * (p.1 0 ^ 2 + p.1 1 ^ 2 - 5) = 0 := by
      have := congrArg (fun v : E3 => v 1) hp; simpa [grad3_torusPhi] using this
    have h2 : p.1 2 = 0 := by
      have := congrArg (fun v : E3 => v 2) hp; simp [grad3_torusPhi] at this; exact this
    rw [h2] at heq
    have hmid : (p.1 0 ^ 2 + p.1 1 ^ 2 - 5) ^ 2 = 16 := by linarith
    have hne5 : p.1 0 ^ 2 + p.1 1 ^ 2 - 5 ≠ 0 := by
      intro h; rw [h] at hmid; norm_num at hmid
    have hp0 : p.1 0 = 0 := by
      have := (mul_eq_zero.mp h0).resolve_right hne5; linarith
    have hp1 : p.1 1 = 0 := by
      have := (mul_eq_zero.mp h1).resolve_right hne5; linarith
    rw [hp0, hp1] at hmid; norm_num at hmid

/-- Stereographic torus patch `φ_{σ₁, σ₂} : E2 → E3` (`σ₁² = 1, σ₂² = 1`). -/
def torusStereoAmb (σ₁ σ₂ : ℝ) (u : E2) : E3 :=
  let a1 := 2 * u 0 / (1 + u 0 ^ 2)
  let b1 := σ₁ * (1 - u 0 ^ 2) / (1 + u 0 ^ 2)
  let a2 := 2 * u 1 / (1 + u 1 ^ 2)
  let b2 := σ₂ * (1 - u 1 ^ 2) / (1 + u 1 ^ 2)
  let r := Real.sqrt (5 + 4 * b2)
  vec3 (r * a1) (r * b1) (4 * a2)

theorem torus_radicand_pos {σ₂ : ℝ} (hσ₂ : σ₂ ^ 2 = 1) (s : ℝ) :
    0 < 5 + 4 * (σ₂ * (1 - s ^ 2) / (1 + s ^ 2)) := by
  have hsq : (σ₂ * (1 - s ^ 2) / (1 + s ^ 2)) ^ 2 ≤ 1 ^ 2 := by
    rw [div_pow, mul_pow, hσ₂, one_mul, one_pow, div_le_one (by positivity)]
    nlinarith [sq_nonneg s]
  have habs := sq_le_sq.mp hsq
  norm_num at habs
  linarith [(abs_le.mp habs).1]

theorem contDiff_torusStereoAmb {σ₁ σ₂ : ℝ} (hσ₂ : σ₂ ^ 2 = 1) :
    ContDiff ℝ ∞ (torusStereoAmb σ₁ σ₂) := by
  have hu0 : ContDiff ℝ ∞ (fun u : E2 => u 0) := (projCoord 0).contDiff
  have hu1 : ContDiff ℝ ∞ (fun u : E2 => u 1) := (projCoord 1).contDiff
  have hd0 : ContDiff ℝ ∞ (fun u : E2 => 1 + u 0 ^ 2) := contDiff_const.add (hu0.pow 2)
  have hd1 : ContDiff ℝ ∞ (fun u : E2 => 1 + u 1 ^ 2) := contDiff_const.add (hu1.pow 2)
  have ha1 := ((contDiff_const (c := (2 : ℝ))).mul hu0).div hd0
    (fun u => (denom_pos (u 0)).ne')
  have hb1 := ((contDiff_const (c := σ₁)).mul
    ((contDiff_const (c := (1 : ℝ))).sub (hu0.pow 2))).div hd0 (fun u => (denom_pos (u 0)).ne')
  have ha2 := ((contDiff_const (c := (2 : ℝ))).mul hu1).div hd1
    (fun u => (denom_pos (u 1)).ne')
  have hb2 := ((contDiff_const (c := σ₂)).mul
    ((contDiff_const (c := (1 : ℝ))).sub (hu1.pow 2))).div hd1 (fun u => (denom_pos (u 1)).ne')
  have hrad : ContDiff ℝ ∞ (fun u : E2 => 5 + 4 * (σ₂ * (1 - u 1 ^ 2) / (1 + u 1 ^ 2))) :=
    (contDiff_const (c := (5 : ℝ))).add ((contDiff_const (c := (4 : ℝ))).mul hb2)
  have hr : ContDiff ℝ ∞ (fun u : E2 =>
      Real.sqrt (5 + 4 * (σ₂ * (1 - u 1 ^ 2) / (1 + u 1 ^ 2)))) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      hrad.contDiffAt.sqrt (torus_radicand_pos hσ₂ (u 1)).ne'
  exact contDiff_vec3 (hr.mul ha1) (hr.mul hb1) ((contDiff_const (c := (4 : ℝ))).mul ha2)

theorem torusPhi_torusStereoAmb {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (u : E2) :
    torusPhi (torusStereoAmb σ₁ σ₂ u) = 0 := by
  rw [torusPhi_eq_sq]
  unfold torusStereoAmb
  simp only [vec3_zero, vec3_one, vec3_two]
  set a1 := 2 * u 0 / (1 + u 0 ^ 2)
  set b1 := σ₁ * (1 - u 0 ^ 2) / (1 + u 0 ^ 2)
  set a2 := 2 * u 1 / (1 + u 1 ^ 2)
  set b2 := σ₂ * (1 - u 1 ^ 2) / (1 + u 1 ^ 2)
  have hc1 : a1 ^ 2 + b1 ^ 2 = 1 := by
    dsimp [a1, b1]
    have hd : 1 + u 0 ^ 2 ≠ 0 := (denom_pos (u 0)).ne'
    simp only [div_pow, mul_pow, hσ₁]; field_simp; ring
  have hc2 : a2 ^ 2 + b2 ^ 2 = 1 := by
    dsimp [a2, b2]
    have hd : 1 + u 1 ^ 2 ≠ 0 := (denom_pos (u 1)).ne'
    simp only [div_pow, mul_pow, hσ₂]; field_simp; ring
  have hsq : (Real.sqrt (5 + 4 * b2)) ^ 2 = 5 + 4 * b2 :=
    Real.sq_sqrt (torus_radicand_pos hσ₂ (u 1)).le
  calc
    (4 * a2) ^ 2 + ((Real.sqrt (5 + 4 * b2) * a1) ^ 2 +
        (Real.sqrt (5 + 4 * b2) * b1) ^ 2 - 5) ^ 2 - 16
      = 16 * a2 ^ 2 + ((Real.sqrt (5 + 4 * b2)) ^ 2 * (a1 ^ 2 + b1 ^ 2) - 5) ^ 2 - 16 := by ring
    _ = 16 * (a2 ^ 2 + b2 ^ 2) - 16 := by rw [hsq, hc1]; ring
    _ = 0 := by rw [hc2]; ring

def torusStereo (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (u : E2) : TorusSurface :=
  ⟨torusStereoAmb σ₁ σ₂ u, torusPhi_torusStereoAmb hσ₁ hσ₂ u⟩

theorem contMDiffOn_torusStereo {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (torusStereo σ₁ σ₂ hσ₁ hσ₂) Set.univ :=
  contMDiffOn_codRestrict_regularSurface
    (contDiff_torusStereoAmb hσ₂).contMDiff.contMDiffOn
    (torusPhi_torusStereoAmb hσ₁ hσ₂)

lemma circle_stereo_hit {α β : ℝ} (hc : α ^ 2 + β ^ 2 = 1) :
    ∃ (σ : ℝ) (_hσ : σ ^ 2 = 1) (s : ℝ),
      2 * s / (1 + s ^ 2) = α ∧ σ * (1 - s ^ 2) / (1 + s ^ 2) = β := by
  by_cases hb : 0 ≤ β
  · refine ⟨1, by norm_num, α / (1 + β), ?_, ?_⟩
    · have hd : 1 + β ≠ 0 := by linarith
      have hd2 : 1 + (α / (1 + β)) ^ 2 = 2 / (1 + β) := by field_simp; linarith
      rw [hd2]; field_simp
    · have hd : 1 + β ≠ 0 := by linarith
      have hd2 : 1 + (α / (1 + β)) ^ 2 = 2 / (1 + β) := by field_simp; linarith
      rw [hd2]; field_simp; linarith
  · have hb' : β < 0 := lt_of_not_ge hb
    refine ⟨-1, by norm_num, α / (1 - β), ?_, ?_⟩
    · have hd : 1 - β ≠ 0 := by linarith
      have hd2 : 1 + (α / (1 - β)) ^ 2 = 2 / (1 - β) := by field_simp; linarith
      rw [hd2]; field_simp
    · have hd : 1 - β ≠ 0 := by linarith
      have hd2 : 1 + (α / (1 - β)) ^ 2 = 2 / (1 - β) := by field_simp; linarith
      rw [hd2]; field_simp; linarith

theorem torus_covered_by_stereo (p : TorusSurface) :
    ∃ (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (u : E2),
      torusStereo σ₁ σ₂ hσ₁ hσ₂ u = p := by
  have hr_ge : 1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 := (torus_radius_bounds p).1
  set r := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 := Real.sq_sqrt (by linarith)
  have hc1 : (p.1 0 / r) ^ 2 + (p.1 1 / r) ^ 2 = 1 := by field_simp; linarith
  have hc2 : (p.1 2 / 4) ^ 2 + ((r ^ 2 - 5) / 4) ^ 2 = 1 := by
    have h := p.2; rw [torusPhi_eq_sq] at h
    rw [hr_sq]; linarith
  obtain ⟨σ₁, hσ₁, s₁, hs₁a, hs₁b⟩ := circle_stereo_hit hc1
  obtain ⟨σ₂, hσ₂, s₂, hs₂a, hs₂b⟩ := circle_stereo_hit hc2
  refine ⟨σ₁, σ₂, hσ₁, hσ₂, vec2 s₁ s₂, ?_⟩
  apply Subtype.ext
  have hrad : Real.sqrt (5 + 4 * (σ₂ * (1 - s₂ ^ 2) / (1 + s₂ ^ 2))) = r := by
    rw [hs₂b]
    have : 5 + 4 * ((r ^ 2 - 5) / 4) = r ^ 2 := by ring
    rw [this, Real.sqrt_sq hr_pos.le]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, torusStereo, torusStereoAmb, vec2_zero, vec2_one, vec3_zero, hrad,
      hs₁a, mul_div_cancel₀ _ hr_ne]
  · simp only [Fin.mk_one, torusStereo, torusStereoAmb, vec2_zero, vec2_one, vec3_one, hrad,
      hs₁b, mul_div_cancel₀ _ hr_ne]
  · simp only [Fin.reduceFinMk, torusStereo, torusStereoAmb, vec2_one, vec3_two, hs₂a]
    ring

instance instCompactSpaceTorusSurface : CompactSpace TorusSurface := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed {q : E3 | torusPhi q = 0} :=
    isClosed_eq contDiff_torusPhi.continuous continuous_const
  have hsub : {q : E3 | torusPhi q = 0} ⊆ Metric.closedBall (0 : E3) 5 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    change torusPhi q = 0 at hq
    rw [torusPhi_eq_sq] at hq
    have h1 : (q 0 ^ 2 + q 1 ^ 2 - 5) ^ 2 ≤ 4 ^ 2 := by nlinarith [sq_nonneg (q 2)]
    have habs := sq_le_sq.mp h1
    norm_num at habs
    have h2 : q 0 ^ 2 + q 1 ^ 2 ≤ 9 := by linarith [(abs_le.mp habs).2]
    have h3 : q 2 ^ 2 ≤ 16 := by nlinarith [sq_nonneg (q 0 ^ 2 + q 1 ^ 2 - 5)]
    have hnorm : ‖q‖ ^ 2 ≤ 5 ^ 2 := by rw [norm_sq_vec3]; linarith
    nlinarith [norm_nonneg q]
  exact isCompact_iff_isCompact_univ.mp
    ((isCompact_closedBall (0 : E3) 5).of_isClosed_subset hclosed hsub)

instance instConnectedSpaceTorusSurface : ConnectedSpace TorusSurface := by
  rw [connectedSpace_iff_univ]
  let f11 := torusStereo 1 1 (by norm_num) (by norm_num)
  let f1m := torusStereo 1 (-1) (by norm_num) (by norm_num)
  let fm1 := torusStereo (-1) 1 (by norm_num) (by norm_num)
  let fmm := torusStereo (-1) (-1) (by norm_num) (by norm_num)
  have hc11 : Continuous f11 := continuousOn_univ.mp (contMDiffOn_torusStereo (by norm_num) (by norm_num)).continuousOn
  have hc1m : Continuous f1m := continuousOn_univ.mp (contMDiffOn_torusStereo (by norm_num) (by norm_num)).continuousOn
  have hcm1 : Continuous fm1 := continuousOn_univ.mp (contMDiffOn_torusStereo (by norm_num) (by norm_num)).continuousOn
  have hcmm : Continuous fmm := continuousOn_univ.mp (contMDiffOn_torusStereo (by norm_num) (by norm_num)).continuousOn
  let uBase := vec2 1 1
  have h1m : f1m uBase = f11 uBase := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [f1m, f11, torusStereo, torusStereoAmb, uBase]
  have hm1 : fm1 uBase = f11 uBase := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [fm1, f11, torusStereo, torusStereoAmb, uBase]
  have hmm : fmm uBase = f11 uBase := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [fmm, f11, torusStereo, torusStereoAmb, uBase]
  have hu1 : IsConnected (Set.range f11 ∪ Set.range f1m) :=
    (isConnected_range hc11).union ⟨f11 uBase, ⟨uBase, rfl⟩, ⟨uBase, h1m⟩⟩
      (isConnected_range hc1m)
  have hu2 : IsConnected ((Set.range f11 ∪ Set.range f1m) ∪ Set.range fm1) :=
    hu1.union ⟨f11 uBase, Or.inl ⟨uBase, rfl⟩, ⟨uBase, hm1⟩⟩
      (isConnected_range hcm1)
  have hu3 : IsConnected (((Set.range f11 ∪ Set.range f1m) ∪ Set.range fm1) ∪ Set.range fmm) :=
    hu2.union ⟨f11 uBase, Or.inl (Or.inl ⟨uBase, rfl⟩), ⟨uBase, hmm⟩⟩
      (isConnected_range hcmm)
  have huniv : (Set.univ : Set TorusSurface) =
      ((Set.range f11 ∪ Set.range f1m) ∪ Set.range fm1) ∪ Set.range fmm := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, u, rfl⟩ := torus_covered_by_stereo p
    rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨u, rfl⟩))
    · exact Or.inl (Or.inr ⟨u, rfl⟩)
    · exact Or.inr ⟨u, rfl⟩
  rwa [huniv]

theorem isOrientedManifold_torusSurface : IsOrientedManifold 2 TorusSurface :=
  isOrientedManifold_regularSurface ⟨torusStereo 1 1 (by norm_num) (by norm_num) 0⟩

/-- 1D figure-eight curve `w₁(α, β) = ((α / (1 + β²)), (-α β / (1 + β²))) ∈ Amb 1` on `S¹`. -/
def w1Circle (α β : ℝ) : Amb 1 :=
  ambPair ((α / (1 + β ^ 2)) • (eCoord 0 : Ek 1))
    ((-(α * β) / (1 + β ^ 2)) • (eCoord 0 : Ek 1))

theorem w1Circle_stereo {σ : ℝ} (hσ : σ ^ 2 = 1) (s : ℝ) :
    w1Circle (2 * s / (1 + s ^ 2)) (σ * (1 - s ^ 2) / (1 + s ^ 2)) =
      whitneyRad 1 σ (s • (eCoord 0 : Ek 1)) := by
  have hd : 1 + s ^ 2 ≠ 0 := (denom_pos s).ne'
  have hd2 : 1 + (s ^ 2) ^ 2 ≠ 0 := (denom_pos (s ^ 2)).ne'
  have hden : 1 + (σ * (1 - s ^ 2) / (1 + s ^ 2)) ^ 2 = 2 * (1 + (s ^ 2) ^ 2) / (1 + s ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, hσ]; field_simp; ring
  have hs_sq : ⟪s • (eCoord 0 : Ek 1), s • (eCoord 0 : Ek 1)⟫ = s ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_eCoord]; simp; ring
  have he0 : (eCoord 0 : Ek 1) 0 = 1 := eCoord_apply 0 0
  ext m
  cases m with
  | inl j =>
    fin_cases j
    simp only [Fin.zero_eta, w1Circle, whitneyRad, radVec, hs_sq, ambPair_inl, PiLp.smul_apply,
      smul_eq_mul, he0, mul_one]
    rw [hden]; dsimp [wA]; field_simp
  | inr j =>
    fin_cases j
    simp only [Fin.zero_eta, w1Circle, whitneyRad, radVec, hs_sq, ambPair_inr, PiLp.smul_apply,
      smul_eq_mul, he0, mul_one]
    rw [hden]; dsimp [wB]; field_simp; ring

/-- Ambient product Whitney map `W₁ × W₁ : E3 → Amb 2` (smooth on `{x² + y² > 0} ⊇ TorusSurface`). -/
def W1xW1Amb (q : E3) : Amb 2 :=
  let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  embAmb1 0 (w1Circle (q 0 / r) (q 1 / r)) +
    embAmb1 1 (w1Circle (q 2 / 4) ((q 0 ^ 2 + q 1 ^ 2 - 5) / 4))

def W1xW1Surf (p : TorusSurface) : Amb 2 := W1xW1Amb p.1

theorem contDiffOn_W1xW1Amb :
    ContDiffOn ℝ ∞ W1xW1Amb {q : E3 | 0 < q 0 ^ 2 + q 1 ^ 2} := by
  have hw1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w1Circle p.1 p.2) := by
    have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 + p.2 ^ 2) :=
      contDiff_const.add (contDiff_snd.pow 2)
    have hne : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => (denom_pos p.2).ne'
    unfold w1Circle ambPair
    exact ((inlAmb 1).contDiff.comp ((contDiff_fst.div hd hne).smul contDiff_const)).add
      ((inrAmb 1).contDiff.comp
        (((contDiff_fst.mul contDiff_snd).neg.div hd hne).smul contDiff_const))
  intro q hq
  have hq_pos : 0 < q 0 ^ 2 + q 1 ^ 2 := hq
  have h0 : ContDiffAt ℝ ∞ (fun x : E3 => x 0) q := (projCoord 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun x : E3 => x 1) q := (projCoord 1).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x : E3 => x 2) q := (projCoord 2).contDiff.contDiffAt
  have hr2 := (h0.pow 2).add (h1.pow 2)
  have hr : ContDiffAt ℝ ∞ (fun x : E3 => Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) q :=
    hr2.sqrt hq_pos.ne'
  have hr_ne : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hc1 := hw1.contDiffAt.comp q ((h0.div hr hr_ne).prodMk (h1.div hr hr_ne))
  have hc2 := hw1.contDiffAt.comp q
    ((h2.div_const 4).prodMk ((hr2.sub (contDiffAt_const (c := (5 : ℝ)))).div_const 4))
  exact (((embAmb1 0).contDiff.contDiffAt.comp q hc1).add
    ((embAmb1 1).contDiff.contDiffAt.comp q hc2)).contDiffWithinAt

theorem W1xW1Surf_comp_torusStereo {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (u : E2) :
    W1xW1Surf (torusStereo σ₁ σ₂ hσ₁ hσ₂ u) =
      prodCurve (whitneyRad 1 σ₁) (whitneyRad 1 σ₂) u := by
  unfold W1xW1Surf W1xW1Amb torusStereo torusStereoAmb prodCurve
  simp only [vec3_zero, vec3_one, vec3_two]
  set a1 := 2 * u 0 / (1 + u 0 ^ 2)
  set b1 := σ₁ * (1 - u 0 ^ 2) / (1 + u 0 ^ 2)
  set a2 := 2 * u 1 / (1 + u 1 ^ 2)
  set b2 := σ₂ * (1 - u 1 ^ 2) / (1 + u 1 ^ 2)
  set R := Real.sqrt (5 + 4 * b2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (torus_radicand_pos hσ₂ (u 1))
  have hR_sq : R ^ 2 = 5 + 4 * b2 := Real.sq_sqrt (torus_radicand_pos hσ₂ (u 1)).le
  have hc1 : a1 ^ 2 + b1 ^ 2 = 1 := by
    dsimp [a1, b1]
    have hd : 1 + u 0 ^ 2 ≠ 0 := (denom_pos (u 0)).ne'
    simp only [div_pow, mul_pow, hσ₁]; field_simp; ring
  have hsum : (R * a1) ^ 2 + (R * b1) ^ 2 = R ^ 2 := by
    calc (R * a1) ^ 2 + (R * b1) ^ 2 = R ^ 2 * (a1 ^ 2 + b1 ^ 2) := by ring
      _ = R ^ 2 := by rw [hc1, mul_one]
  have hsqrt : Real.sqrt ((R * a1) ^ 2 + (R * b1) ^ 2) = R := by
    rw [hsum, Real.sqrt_sq hR_pos.le]
  rw [hsqrt, mul_div_cancel_left₀ a1 hR_pos.ne', mul_div_cancel_left₀ b1 hR_pos.ne',
    mul_div_cancel_left₀ a2 (by norm_num : (4 : ℝ) ≠ 0)]
  have hb2_eq : ((R * a1) ^ 2 + (R * b1) ^ 2 - 5) / 4 = b2 := by
    rw [hsum, hR_sq]; ring
  rw [hb2_eq, w1Circle_stereo hσ₁ (u 0), w1Circle_stereo hσ₂ (u 1)]
  rfl

/-- **Unconditional Genus-`1` Product Whitney Torus Self-Shrinker Manifold Theorem (`c = 6`):** -/
theorem productWhitneyTorus_manifold_shrinker :
    IsLagImmersionManifold 2 (JAmb 2) W1xW1Surf ∧
      IsShrinkerManifold 2 (JAmb 2) W1xW1Surf 6 := by
  have hopen : IsOpen {q : E3 | 0 < q 0 ^ 2 + q 1 ^ 2} :=
    isOpen_lt continuous_const
      ((((projCoord 0 : E3 →L[ℝ] ℝ).continuous.pow 2).add
        ((projCoord 1 : E3 →L[ℝ] ℝ).continuous.pow 2)))
  have hsub : ∀ p : TorusSurface, p.1 ∈ {q : E3 | 0 < q 0 ^ 2 + q 1 ^ 2} := by
    intro p; change 0 < p.1 0 ^ 2 + p.1 1 ^ 2; linarith [(torus_radius_bounds p).1]
  have hFs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Amb 2) ∞ W1xW1Surf :=
    contMDiff_of_ambient hopen hsub contDiffOn_W1xW1Amb
  apply isLagImmersion_and_isShrinker_of_param hFs
  intro p
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, u₀, hu₀⟩ := torus_covered_by_stereo p
  refine ⟨Set.univ, torusStereo σ₁ σ₂ hσ₁ hσ₂, prodCurve (whitneyRad 1 σ₁) (whitneyRad 1 σ₂),
    u₀, isOpen_univ, mem_univ u₀, hu₀, contMDiffOn_torusStereo hσ₁ hσ₂,
    fun y _ => W1xW1Surf_comp_torusStereo hσ₁ hσ₂ y,
    (contDiff_prodCurve (contDiff_whitneyRad 1 σ₁) (contDiff_whitneyRad 1 σ₂)).contDiffOn,
    fun y _ => (prodWhitney1_lagImmersion_and_shrinker hσ₁ hσ₂ y).1,
    fun y _ => (prodWhitney1_lagImmersion_and_shrinker hσ₁ hσ₂ y).2.1,
    fun y _ => (prodWhitney1_lagImmersion_and_shrinker hσ₁ hσ₂ y).2.2⟩

end HigherGenusShrinkers
