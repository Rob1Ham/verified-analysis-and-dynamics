import HigherGenusShrinkers.ManifoldShrinkerCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regular Smooth Oriented Closed Surfaces in `ℝ³` in Pure Mathlib4

Constructs a unified `ChartedSpace E2`, `IsManifold 𝓘(ℝ, E2) ∞`, and `IsOrientedManifold 2`
structure on any regular `C^∞` level-set surface `RegularSurface Φ := {p : E3 // Φ p = 0}` in
`E3 = EuclideanSpace ℝ (Fin 3)` whose Euclidean gradient `grad3 Φ p` is nonvanishing on `{Φ = 0}`:

1. **Oriented tangent-normal chart map `Ψ_p : E3 → E2 × ℝ`:**
   At each `p : RegularSurface Φ`, constructs an explicit orthogonal frame `(t1, t2, g)` with
   `g = grad3 Φ p.1 ≠ 0`, `t1 ≠ 0`, `⟪g, t1⟫ = 0`, `t2 = g × t1`, and restricts the `C^∞` local
   diffeomorphism `Ψ_p(q) = ((⟪q - p, t1⟫, ⟪q - p, t2⟫), Φ(q))` to the open half-space neighborhood
   `U_pos(p) = {q : E3 | 0 < ⟪grad3 Φ q, g⟫}` where `DΨ_p(q)` is everywhere invertible.
2. **Smooth atlas (`IsManifold 𝓘(ℝ, E2) ∞`):**
   Slices `E_p : OpenPartialHomeomorph E3 (E2 × ℝ)` along `{Φ = 0} ↔ {s = 0}` to obtain an
   `OpenPartialHomeomorph (RegularSurface Φ) E2` at every `p`, and proves `C^∞` overlap
   compatibility via `OpenPartialHomeomorph.contDiffAt_symm` and `isManifold_of_contDiffOn`.
3. **Exact Lagrange cross-product Jacobian positivity (`IsOrientedManifold 2`):**
   Proves that at every overlap point `q = chart_p.symm y`, the `2 × 2` transition Jacobian
   determinant satisfies the exact closed-form identity
   `det(Dτ_{p → p'}(y)) = (‖t1(p')‖² ⟪grad3 Φ q, g(p')⟫) / (‖t1(p)‖² ⟪grad3 Φ q, g(p)⟫) > 0`.
4. **Ambient `C^∞` restriction & codomain restriction lemmas:**
   Proves `contMDiff_coe_regularSurface`, `contMDiff_of_ambient`, and
   `contMDiffOn_codRestrict_regularSurface` for seamless manifold calculus on all `M_g ⊂ ℝ³`.
-/

noncomputable section

open Classical Set Filter Finset Function
open scoped Manifold Topology ContDiff InnerProductSpace RealInnerProductSpace BigOperators

namespace HigherGenusShrinkers

/-! ## 1. 3D Cross Product, Vector Triple Product, Gradient Vector, and Oriented Tangent Frame -/

/-- Construct a vector in `E3` from three real coordinates. -/
def vec3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

theorem inner_vec3 (u v : E3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_sq_vec3 (u : E3) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  ring

/-- Standard 3D cross product on `E3`. -/
def cross3 (u v : E3) : E3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

@[simp] theorem cross3_zero_left (v : E3) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp [cross3, vec3]

theorem inner_cross3_left (u v : E3) : ⟪cross3 u v, u⟫ = 0 := by
  simp only [inner_vec3, cross3, vec3_zero, vec3_one, vec3_two]; ring

theorem inner_cross3_right (u v : E3) : ⟪cross3 u v, v⟫ = 0 := by
  simp only [inner_vec3, cross3, vec3_zero, vec3_one, vec3_two]; ring

/-- Vector triple product identity: `(a × b) × c = ⟪a, c⟫ • b - ⟪b, c⟫ • a`. -/
theorem cross3_cross3 (a b c : E3) :
    cross3 (cross3 a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  ext i
  fin_cases i <;> simp [cross3, vec3, inner_vec3] <;> ring

/-- Lagrange's 3D cross-product identity: `⟪a × b, c × d⟫ = ⟪a, c⟫⟪b, d⟫ - ⟪a, d⟫⟪b, c⟫`. -/
theorem inner_cross3_cross3 (a b c d : E3) :
    ⟪cross3 a b, cross3 c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_vec3, cross3, vec3_zero, vec3_one, vec3_two]; ring

/-- Construct a vector in `E2` from two real coordinates. -/
def vec2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

theorem contDiff_vec2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f₁ f₂ : W → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun w => vec2 (f₁ w) (f₂ w)) := by
  have heq : (fun w => vec2 (f₁ w) (f₂ w)) =
      fun w => f₁ w • (eCoord 0 : E2) + f₂ w • (eCoord 1 : E2) := by
    ext w i; fin_cases i <;> simp [vec2, eCoord]
  rw [heq]
  exact (h₁.smul contDiff_const).add (h₂.smul contDiff_const)

theorem contDiff_vec3 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f₁ f₂ f₃ : W → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun w => vec3 (f₁ w) (f₂ w) (f₃ w)) := by
  have heq : (fun w => vec3 (f₁ w) (f₂ w) (f₃ w)) =
      fun w => f₁ w • (eCoord 0 : E3) + f₂ w • (eCoord 1 : E3) + f₃ w • (eCoord 2 : E3) := by
    ext w i; fin_cases i <;> simp [vec3, eCoord]
  rw [heq]
  exact ((h₁.smul contDiff_const).add (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

/-- Euclidean gradient vector `∇Φ(q) ∈ E3` of `Φ : E3 → ℝ`. -/
def grad3 (Φ : E3 → ℝ) (q : E3) : E3 :=
  vec3 (fderiv ℝ Φ q (eCoord 0)) (fderiv ℝ Φ q (eCoord 1)) (fderiv ℝ Φ q (eCoord 2))

theorem inner_grad3 (Φ : E3 → ℝ) (q v : E3) : ⟪grad3 Φ q, v⟫ = fderiv ℝ Φ q v := by
  conv_rhs => rw [← sum_projCoord_smul v]
  rw [map_sum, Fin.sum_univ_three]
  simp only [map_smul, projCoord, PiLp.proj_apply, inner_vec3, grad3,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

theorem contDiff_grad3 {Φ : E3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (grad3 Φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (m := ∞) le_rfl
  exact contDiff_vec3 (hd.clm_apply contDiff_const) (hd.clm_apply contDiff_const)
    (hd.clm_apply contDiff_const)

/-- First tangent frame vector `t1(g)` orthogonal to a nonzero normal `g ∈ E3`. -/
def frameT1 (g : E3) : E3 :=
  if g 0 = 0 ∧ g 1 = 0 then vec3 1 0 0 else vec3 (-g 1) (g 0) 0

/-- Second tangent frame vector `t2(g) = g × t1(g)`, completing a right-handed orthogonal frame. -/
def frameT2 (g : E3) : E3 := cross3 g (frameT1 g)

theorem inner_g_frameT1 (g : E3) : ⟪g, frameT1 g⟫ = 0 := by
  unfold frameT1
  split_ifs with h
  · simp [inner_vec3, h.1]
  · simp [inner_vec3]; ring

theorem norm_sq_frameT1_pos (g : E3) : 0 < ‖frameT1 g‖ ^ 2 := by
  unfold frameT1
  split_ifs with h
  · simp [norm_sq_vec3]
  · rw [norm_sq_vec3]
    simp only [vec3_zero, vec3_one, vec3_two]
    by_cases h0 : g 0 = 0
    · have h1 : g 1 ≠ 0 := fun h1 => h ⟨h0, h1⟩
      have hp : 0 < (-g 1) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr h1)
      linarith [sq_nonneg (g 0)]
    · have hp : 0 < (g 0) ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (-g 1)]

theorem cross3_frameT1_frameT2 (g : E3) :
    cross3 (frameT1 g) (frameT2 g) = (‖frameT1 g‖ ^ 2) • g := by
  have h1 : cross3 (cross3 g (frameT1 g)) (frameT1 g) =
      ⟪g, frameT1 g⟫ • frameT1 g - ⟪frameT1 g, frameT1 g⟫ • g :=
    cross3_cross3 g (frameT1 g) (frameT1 g)
  rw [inner_g_frameT1, zero_smul, zero_sub, real_inner_self_eq_norm_sq] at h1
  have hskew : ∀ a b : E3, cross3 a b = -cross3 b a := by
    intro a b; ext i; fin_cases i <;> simp [cross3, vec3] <;> ring
  rw [frameT2, hskew (frameT1 g) (cross3 g (frameT1 g)), h1, neg_neg]

theorem inner_frameT1_frameT2 (g : E3) : ⟪frameT1 g, frameT2 g⟫ = 0 := by
  rw [frameT2, real_inner_comm]
  exact inner_cross3_right g (frameT1 g)

theorem inner_g_frameT2 (g : E3) : ⟪g, frameT2 g⟫ = 0 := by
  rw [frameT2, real_inner_comm]
  exact inner_cross3_left g (frameT1 g)

theorem norm_sq_frameT2_eq (g : E3) : ‖frameT2 g‖ ^ 2 = ‖g‖ ^ 2 * ‖frameT1 g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frameT2, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, inner_g_frameT1]
  ring

/-! ## 2. Regular Level-Set Surface `RegularSurface Φ` and Its Smooth Oriented Atlas -/

/-- Subtype `{p ∈ ℝ³ : Φ(p) = 0}` equipped with its subspace topology (`T2Space` automatic). -/
abbrev RegularSurface (Φ : E3 → ℝ) : Type := {p : E3 // Φ p = 0}

/-- Smoothness and regularity data for a level-set surface `{Φ = 0} ⊂ ℝ³`. -/
class RegularSurfaceData (Φ : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  reg : ∀ p : RegularSurface Φ, grad3 Φ p.1 ≠ 0

section ChartConstruction

variable {Φ : E3 → ℝ}

/-- Ambient `C^∞` chart map `Ψ_p : E3 → E2 × ℝ` centered at `p : RegularSurface Φ`. -/
def ambChartMap (p : RegularSurface Φ) (q : E3) : E2 × ℝ :=
  let g := grad3 Φ p.1
  (vec2 ⟪frameT1 g, q - p.1⟫ ⟪frameT2 g, q - p.1⟫, Φ q)

theorem ambChartMap_self (p : RegularSurface Φ) : ambChartMap p p.1 = (0, 0) := by
  simp only [ambChartMap, sub_self, inner_zero_right, p.2]
  ext i
  · fin_cases i <;> simp [vec2]
  · rfl

/-- Explicit Fréchet derivative of `ambChartMap p` at any `q : E3`. -/
def ambChartDeriv (p : RegularSurface Φ) (q : E3) : E3 →L[ℝ] E2 × ℝ :=
  let g := grad3 Φ p.1
  let L1 : E3 →L[ℝ] ℝ := innerSL ℝ (frameT1 g)
  let L2 : E3 →L[ℝ] ℝ := innerSL ℝ (frameT2 g)
  let Lvec : E3 →L[ℝ] E2 := L1.smulRight (eCoord 0) + L2.smulRight (eCoord 1)
  Lvec.prod (fderiv ℝ Φ q)

theorem ambChartDeriv_apply (p : RegularSurface Φ) (q v : E3) :
    ambChartDeriv p q v =
      (vec2 ⟪v, frameT1 (grad3 Φ p.1)⟫ ⟪v, frameT2 (grad3 Φ p.1)⟫, ⟪grad3 Φ q, v⟫) := by
  rw [inner_grad3]
  ext i
  · fin_cases i <;> simp [ambChartDeriv, vec2, eCoord, real_inner_comm]
  · simp [ambChartDeriv]

variable [hData : RegularSurfaceData Φ]

theorem contDiff_ambChartMap (p : RegularSurface Φ) : ContDiff ℝ ∞ (ambChartMap p) := by
  let g := grad3 Φ p.1
  have hsub : ContDiff ℝ ∞ (fun q : E3 => q - p.1) := contDiff_id.sub contDiff_const
  have h1 : ContDiff ℝ ∞ (fun q : E3 => ⟪frameT1 g, q - p.1⟫) := contDiff_const.inner ℝ hsub
  have h2 : ContDiff ℝ ∞ (fun q : E3 => ⟪frameT2 g, q - p.1⟫) := contDiff_const.inner ℝ hsub
  exact (contDiff_vec2 h1 h2).prodMk hData.smooth

theorem hasFDerivAt_ambChartMap (p : RegularSurface Φ) (q : E3) :
    HasFDerivAt (ambChartMap p) (ambChartDeriv p q) q := by
  let g := grad3 Φ p.1
  have h1 : HasFDerivAt (fun x : E3 => ⟪frameT1 g, x - p.1⟫) (innerSL ℝ (frameT1 g)) q := by
    have heq1 : (fun x : E3 => ⟪frameT1 g, x - p.1⟫) =
        fun x : E3 => (innerSL ℝ (frameT1 g)) x - ⟪frameT1 g, p.1⟫ := by
      ext x; simp [inner_sub_right]
    rw [heq1]
    exact (innerSL ℝ (frameT1 g)).hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (fun x : E3 => ⟪frameT2 g, x - p.1⟫) (innerSL ℝ (frameT2 g)) q := by
    have heq2 : (fun x : E3 => ⟪frameT2 g, x - p.1⟫) =
        fun x : E3 => (innerSL ℝ (frameT2 g)) x - ⟪frameT2 g, p.1⟫ := by
      ext x; simp [inner_sub_right]
    rw [heq2]
    exact (innerSL ℝ (frameT2 g)).hasFDerivAt.sub_const _
  have hvec : HasFDerivAt (fun x : E3 =>
      ⟪frameT1 g, x - p.1⟫ • (eCoord 0 : E2) + ⟪frameT2 g, x - p.1⟫ • (eCoord 1 : E2))
      ((innerSL ℝ (frameT1 g)).smulRight (eCoord 0) +
        (innerSL ℝ (frameT2 g)).smulRight (eCoord 1)) q :=
    (h1.smul_const (eCoord 0)).add (h2.smul_const (eCoord 1))
  have heq : (fun x : E3 => vec2 ⟪frameT1 g, x - p.1⟫ ⟪frameT2 g, x - p.1⟫) =
      fun x : E3 =>
        ⟪frameT1 g, x - p.1⟫ • (eCoord 0 : E2) + ⟪frameT2 g, x - p.1⟫ • (eCoord 1 : E2) := by
    ext x i; fin_cases i <;> simp [vec2, eCoord]
  rw [← heq] at hvec
  exact hvec.prodMk (hData.smooth.differentiable (by simp) q).hasFDerivAt

/-- Whenever `0 < ⟪grad3 Φ q, grad3 Φ p.1⟫`, `ambChartDeriv p q` is injective, hence an
equivalence `E3 ≃L[ℝ] E2 × ℝ`. -/
theorem ambChartDeriv_injective (p : RegularSurface Φ) {q : E3}
    (hpos : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫) :
    Function.Injective (ambChartDeriv p q) := by
  let g := grad3 Φ p.1
  have hg : g ≠ 0 := hData.reg p
  have ht1_pos : 0 < ‖frameT1 g‖ ^ 2 := norm_sq_frameT1_pos g
  have hg_pos : 0 < ‖g‖ ^ 2 := by
    have : 0 < ‖g‖ := norm_pos_iff.mpr hg
    positivity
  have ht2_pos : 0 < ‖frameT2 g‖ ^ 2 := by
    rw [norm_sq_frameT2_eq]; positivity
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [ambChartDeriv_apply, Prod.mk_eq_zero] at hv
  have hv1 : ⟪v, frameT1 g⟫ = 0 := by
    have := congrArg (fun u : E2 => u 0) hv.1; simpa [vec2] using this
  have hv2 : ⟪v, frameT2 g⟫ = 0 := by
    have := congrArg (fun u : E2 => u 1) hv.1; simpa [vec2] using this
  -- `w := ‖g‖² • v - ⟪v, g⟫ • g` is orthogonal to `g`, `t1`, and `t2`, so `t2 × w = 0` and `(t2 × w) × t2 = 0`!
  let w : E3 := (‖g‖ ^ 2) • v - ⟪v, g⟫ • g
  have hw_g : ⟪g, w⟫ = 0 := by
    rw [real_inner_comm]
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hw_t1 : ⟪frameT1 g, w⟫ = 0 := by
    rw [real_inner_comm]
    simp only [w, inner_sub_left, real_inner_smul_left, hv1, inner_g_frameT1, mul_zero, sub_zero]
  have hw_t2 : ⟪w, frameT2 g⟫ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, hv2, inner_g_frameT2, mul_zero, sub_zero]
  have hcw : cross3 (frameT2 g) w = 0 := by
    rw [frameT2, cross3_cross3, hw_g, hw_t1, zero_smul, zero_smul, sub_self]
  have hcw2 : cross3 (cross3 (frameT2 g) w) (frameT2 g) = 0 := by
    rw [hcw, cross3_zero_left]
  rw [cross3_cross3, real_inner_self_eq_norm_sq, hw_t2, zero_smul, sub_zero] at hcw2
  have hw0 : w = 0 := (smul_eq_zero.mp hcw2).resolve_left ht2_pos.ne'
  have hv_col : (‖g‖ ^ 2) • v = ⟪v, g⟫ • g := sub_eq_zero.mp hw0
  have hinner_q : ‖g‖ ^ 2 * ⟪grad3 Φ q, v⟫ = ⟪v, g⟫ * ⟪grad3 Φ q, g⟫ := by
    have := congrArg (fun u : E3 => ⟪grad3 Φ q, u⟫) hv_col
    simpa [real_inner_smul_right] using this
  rw [hv.2, mul_zero] at hinner_q
  have hvg0 : ⟪v, g⟫ = 0 := (mul_eq_zero.mp hinner_q.symm).resolve_right hpos.ne'
  rw [hvg0, zero_smul] at hv_col
  exact (smul_eq_zero.mp hv_col).resolve_left hg_pos.ne'

/-- Equivalence `ambChartEquiv p q : E3 ≃L[ℝ] E2 × ℝ` whenever `0 < ⟪grad3 Φ q, grad3 Φ p.1⟫`. -/
def ambChartEquiv (p : RegularSurface Φ) {q : E3}
    (hpos : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫) : E3 ≃L[ℝ] E2 × ℝ :=
  (LinearMap.linearEquivOfInjective (ambChartDeriv p q : E3 →ₗ[ℝ] E2 × ℝ)
    (ambChartDeriv_injective p hpos) (by simp)).toContinuousLinearEquiv

@[simp] theorem coe_ambChartEquiv (p : RegularSurface Φ) {q : E3}
    (hpos : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫) :
    (ambChartEquiv p hpos : E3 →L[ℝ] E2 × ℝ) = ambChartDeriv p q :=
  ContinuousLinearMap.ext fun _ => rfl

theorem inner_grad3_self_pos (p : RegularSurface Φ) :
    0 < ⟪grad3 Φ p.1, grad3 Φ p.1⟫ := by
  rw [real_inner_self_eq_norm_sq]
  have : 0 < ‖grad3 Φ p.1‖ := norm_pos_iff.mpr (hData.reg p)
  positivity

/-- Open half-space neighborhood `U_pos(p) = {q : E3 | 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫}`. -/
def ambPosSet (p : RegularSurface Φ) : Set E3 :=
  {q : E3 | 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫}

theorem isOpen_ambPosSet (p : RegularSurface Φ) : IsOpen (ambPosSet p) :=
  isOpen_lt continuous_const (((contDiff_grad3 hData.smooth).continuous).inner continuous_const)

theorem self_mem_ambPosSet (p : RegularSurface Φ) : p.1 ∈ ambPosSet p :=
  inner_grad3_self_pos p

/-- Ambient `OpenPartialHomeomorph E3 (E2 × ℝ)` around `p.1`, restricted to `ambPosSet p`. -/
def ambChartOPH (p : RegularSurface Φ) : OpenPartialHomeomorph E3 (E2 × ℝ) :=
  let h0 := inner_grad3_self_pos p
  let hf : ContDiffAt ℝ ∞ (ambChartMap p) p.1 := (contDiff_ambChartMap p).contDiffAt
  let hf' : HasFDerivAt (ambChartMap p) (ambChartEquiv p h0 : E3 →L[ℝ] E2 × ℝ) p.1 := by
    rw [coe_ambChartEquiv]
    exact hasFDerivAt_ambChartMap p p.1
  (hf.toOpenPartialHomeomorph (ambChartMap p) hf' (by simp)).restrOpen
    (ambPosSet p) (isOpen_ambPosSet p)

@[simp] theorem ambChartOPH_apply (p : RegularSurface Φ) (q : E3) :
    ambChartOPH p q = ambChartMap p q := rfl

theorem mem_ambChartOPH_source (p : RegularSurface Φ) : p.1 ∈ (ambChartOPH p).source :=
  ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, self_mem_ambPosSet p⟩

theorem ambChartOPH_source_subset_pos (p : RegularSurface Φ) :
    (ambChartOPH p).source ⊆ ambPosSet p :=
  inter_subset_right

/-- `ambChartOPH p` has `C^∞` inverse at **every** point `w ∈ (ambChartOPH p).target`. -/
theorem contDiffAt_ambChartOPH_symm (p : RegularSurface Φ) {w : E2 × ℝ}
    (hw : w ∈ (ambChartOPH p).target) :
    ContDiffAt ℝ ∞ (ambChartOPH p).symm w := by
  let q := (ambChartOPH p).symm w
  have hq_src : q ∈ (ambChartOPH p).source := (ambChartOPH p).map_target hw
  have hq_pos : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫ := ambChartOPH_source_subset_pos p hq_src
  have hf' : HasFDerivAt (ambChartOPH p) (ambChartEquiv p hq_pos : E3 →L[ℝ] E2 × ℝ) q := by
    rw [coe_ambChartEquiv]
    exact hasFDerivAt_ambChartMap p q
  exact (ambChartOPH p).contDiffAt_symm hw hf' (contDiff_ambChartMap p).contDiffAt

theorem hasFDerivAt_ambChartOPH_symm (p : RegularSurface Φ) {w : E2 × ℝ}
    (hw : w ∈ (ambChartOPH p).target) :
    ∃ hpos : 0 < ⟪grad3 Φ ((ambChartOPH p).symm w), grad3 Φ p.1⟫,
      HasFDerivAt (ambChartOPH p).symm ((ambChartEquiv p hpos).symm : E2 × ℝ →L[ℝ] E3) w := by
  let q := (ambChartOPH p).symm w
  have hq_src : q ∈ (ambChartOPH p).source := (ambChartOPH p).map_target hw
  have hpos : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫ := ambChartOPH_source_subset_pos p hq_src
  refine ⟨hpos, (ambChartOPH p).hasFDerivAt_symm hw ?_⟩
  rw [coe_ambChartEquiv]
  exact hasFDerivAt_ambChartMap p q

/-! ### Slicing `ambChartOPH p` to `surfChart p : OpenPartialHomeomorph (RegularSurface Φ) E2` -/

theorem phi_ambChartOPH_symm_zero (p : RegularSurface Φ) {y : E2}
    (hy : (y, (0 : ℝ)) ∈ (ambChartOPH p).target) :
    Φ ((ambChartOPH p).symm (y, 0)) = 0 := by
  have h := (ambChartOPH p).right_inv hy
  rw [ambChartOPH_apply, ambChartMap] at h
  exact congrArg Prod.snd h

/-- Inverse map `E2 → RegularSurface Φ` for the chart centered at `p`. -/
def surfChartInv (p : RegularSurface Φ) (y : E2) : RegularSurface Φ :=
  if hy : (y, (0 : ℝ)) ∈ (ambChartOPH p).target then
    ⟨(ambChartOPH p).symm (y, 0), phi_ambChartOPH_symm_zero p hy⟩
  else p

@[simp] theorem surfChartInv_coe_of_mem (p : RegularSurface Φ) {y : E2}
    (hy : (y, (0 : ℝ)) ∈ (ambChartOPH p).target) :
    (surfChartInv p y).1 = (ambChartOPH p).symm (y, 0) := by
  simp [surfChartInv, hy]

/-- Preferred `OpenPartialHomeomorph (RegularSurface Φ) E2` centered at `p`. -/
def surfChart (p : RegularSurface Φ) : OpenPartialHomeomorph (RegularSurface Φ) E2 where
  toFun x := (ambChartMap p x.1).1
  invFun := surfChartInv p
  source := {x : RegularSurface Φ | x.1 ∈ (ambChartOPH p).source}
  target := {y : E2 | (y, (0 : ℝ)) ∈ (ambChartOPH p).target}
  map_source' := by
    intro x hx
    have h := (ambChartOPH p).map_source hx
    rw [ambChartOPH_apply, ambChartMap, x.2] at h
    exact h
  map_target' := by
    intro y hy
    change (surfChartInv p y).1 ∈ (ambChartOPH p).source
    rw [surfChartInv_coe_of_mem p hy]
    exact (ambChartOPH p).map_target hy
  left_inv' := by
    intro x hx
    have hmap : (ambChartOPH p) x.1 = ((ambChartMap p x.1).1, (0 : ℝ)) := by
      rw [ambChartOPH_apply, ambChartMap, x.2]
    have hy : ((ambChartMap p x.1).1, (0 : ℝ)) ∈ (ambChartOPH p).target := by
      rw [← hmap]; exact (ambChartOPH p).map_source hx
    apply Subtype.ext
    rw [surfChartInv_coe_of_mem p hy, ← hmap, (ambChartOPH p).left_inv hx]
  right_inv' := by
    intro y hy
    rw [surfChartInv_coe_of_mem p hy]
    have h := (ambChartOPH p).right_inv hy
    rw [ambChartOPH_apply] at h
    exact congrArg Prod.fst h
  open_source := (ambChartOPH p).open_source.preimage continuous_subtype_val
  open_target := (ambChartOPH p).open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    ((contDiff_ambChartMap p).continuous.fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    have hpad : Continuous (fun y : E2 => (y, (0 : ℝ))) := continuous_id.prodMk continuous_const
    have hval : ContinuousOn (fun y : E2 => (surfChartInv p y).1)
        {y : E2 | (y, (0 : ℝ)) ∈ (ambChartOPH p).target} := by
      refine (((ambChartOPH p).continuousOn_symm).comp hpad.continuousOn (fun _ hy => hy)).congr ?_
      intro y hy
      exact surfChartInv_coe_of_mem p hy
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hval)
      (fun y => (surfChartInv p y.1).2)

@[simp] theorem surfChart_apply (p x : RegularSurface Φ) :
    surfChart p x = (ambChartMap p x.1).1 := rfl

@[simp] theorem surfChart_self (p : RegularSurface Φ) : surfChart p p = 0 := by
  simp [surfChart_apply, ambChartMap_self]

theorem mem_surfChart_source (p : RegularSurface Φ) : p ∈ (surfChart p).source :=
  mem_ambChartOPH_source p

theorem surfChart_symm_coe {p : RegularSurface Φ} {y : E2} (hy : y ∈ (surfChart p).target) :
    ((surfChart p).symm y).1 = (ambChartOPH p).symm (y, 0) :=
  surfChartInv_coe_of_mem p hy

instance instChartedSpaceRegularSurface : ChartedSpace E2 (RegularSurface Φ) where
  atlas := Set.range (surfChart (Φ := Φ))
  chartAt := surfChart
  mem_chart_source := mem_surfChart_source
  chart_mem_atlas p := ⟨p, rfl⟩

@[simp] theorem chartAt_regularSurface (p : RegularSurface Φ) :
    chartAt E2 p = surfChart p := rfl

@[simp] theorem mChart_regularSurface_source (p : RegularSurface Φ) :
    (mChart 2 p).source = (surfChart p).source := by
  rw [mChart, extChartAt_source, chartAt_regularSurface]

@[simp] theorem mChart_regularSurface_target (p : RegularSurface Φ) :
    (mChart 2 p).target = (surfChart p).target := by
  simp [mChart, chartAt_regularSurface]

@[simp] theorem mChart_regularSurface_apply (p x : RegularSurface Φ) :
    mChart 2 p x = surfChart p x := by
  rw [mChart, extChartAt, chartAt_regularSurface]
  rfl

@[simp] theorem mChart_regularSurface_symm_apply (p : RegularSurface Φ) (y : E2) :
    (mChart 2 p).symm y = (surfChart p).symm y := by
  rw [mChart, extChartAt, chartAt_regularSurface]
  rfl

/-- Smoothness of `(surfChart p).symm` into `E3` on `(surfChart p).target`. -/
theorem contDiffOn_surfChart_symm_coe (p : RegularSurface Φ) :
    ContDiffOn ℝ ∞ (fun y : E2 => ((surfChart p).symm y).1) (surfChart p).target := by
  have hpad : ContDiff ℝ ∞ (fun y : E2 => (y, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  intro y hy
  have h1 : ContDiffAt ℝ ∞ (fun z : E2 => (ambChartOPH p).symm (z, 0)) y :=
    (contDiffAt_ambChartOPH_symm p hy).comp y hpad.contDiffAt
  have hev : (fun z : E2 => ((surfChart p).symm z).1) =ᶠ[𝓝 y]
      fun z : E2 => (ambChartOPH p).symm (z, 0) := by
    filter_upwards [(surfChart p).open_target.mem_nhds hy] with z hz
    exact surfChart_symm_coe hz
  exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **`RegularSurface Φ` is a `C^∞` 2-manifold (`IsManifold 𝓘(ℝ, E2) ∞`).** -/
instance instIsManifoldRegularSurface : IsManifold 𝓘(ℝ, E2) ∞ (RegularSurface Φ) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p, rfl⟩ ⟨p', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id]
  have hsymm : ContDiffOn ℝ ∞ (fun y : E2 => ((surfChart p).symm y).1)
      ((surfChart p).symm ≫ₕ surfChart p').source :=
    (contDiffOn_surfChart_symm_coe p).mono inter_subset_left
  have hproj : ContDiff ℝ ∞ (fun q : E3 => (ambChartMap p' q).1) :=
    (contDiff_ambChartMap p').fst
  refine (hproj.comp_contDiffOn hsymm).congr ?_
  intro _ _
  rfl

/-! ### Exact Lagrange Cross-Product Proof of `IsOrientedManifold 2 (RegularSurface Φ)` -/

/-- **Every regular level-set surface `{Φ = 0} ⊂ ℝ³` is an oriented `C^∞` 2-manifold**:
whenever nonempty, every chart transition map `τ_{p → p'}` has strictly positive `2 × 2`
Jacobian determinant `(‖t1(p')‖² ⟪∇Φ(q), g(p')⟫) / (‖t1(p)‖² ⟪∇Φ(q), g(p)⟫) > 0`. -/
theorem isOrientedManifold_regularSurface (hne : Nonempty (RegularSurface Φ)) :
    IsOrientedManifold 2 (RegularSurface Φ) := by
  refine ⟨hne, fun p p' y hy => ?_⟩
  have hy_tgt : y ∈ (surfChart p).target := by
    have := hy.1; rwa [mChart_regularSurface_target] at this
  have hy_src' : (surfChart p).symm y ∈ (surfChart p').source := by
    have := hy.2
    rwa [Set.mem_preimage, mChart_regularSurface_symm_apply, mChart_regularSurface_source] at this
  let q : E3 := ((surfChart p).symm y).1
  have hq_eq : q = (ambChartOPH p).symm (y, 0) := surfChart_symm_coe hy_tgt
  have hq_pos_p : 0 < ⟪grad3 Φ q, grad3 Φ p.1⟫ :=
    ambChartOPH_source_subset_pos p ((surfChart p).map_target hy_tgt)
  have hq_pos_p' : 0 < ⟪grad3 Φ q, grad3 Φ p'.1⟫ :=
    ambChartOPH_source_subset_pos p' hy_src'
  have ho : IsOpen (mOverlap 2 p p') :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) p) (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) p')
  obtain ⟨hpos_symm, hdsymm⟩ := hasFDerivAt_ambChartOPH_symm p hy_tgt
  have hpad : HasFDerivAt (fun z : E2 => (z, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ E2 ℝ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const (0 : ℝ) y)
  let Dι : E2 →L[ℝ] E3 :=
    ((ambChartEquiv p hpos_symm).symm : E2 × ℝ →L[ℝ] E3).comp (ContinuousLinearMap.inl ℝ E2 ℝ)
  have hd_iota : HasFDerivAt (fun z : E2 => (ambChartOPH p).symm (z, 0)) Dι y :=
    hdsymm.comp y hpad
  have hd_map' : HasFDerivAt (fun x : E3 => (ambChartMap p' x).1)
      ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ambChartDeriv p' q)) ((ambChartOPH p).symm (y, 0)) := by
    rw [← hq_eq]
    exact (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt.comp q (hasFDerivAt_ambChartMap p' q)
  have hev_tr : mTransition 2 p p' =ᶠ[𝓝 y]
      ((fun x : E3 => (ambChartMap p' x).1) ∘ fun z : E2 => (ambChartOPH p).symm (z, 0)) := by
    filter_upwards [ho.mem_nhds hy] with z hz
    have hzt : z ∈ (surfChart p).target := by
      have := hz.1; rwa [mChart_regularSurface_target] at this
    simp only [mTransition, Function.comp_apply, mChart_regularSurface_apply,
      mChart_regularSurface_symm_apply, surfChart_apply, surfChart_symm_coe hzt]
  have hd_tr : HasFDerivAt (mTransition 2 p p')
      (((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ambChartDeriv p' q)).comp Dι) y :=
    (hd_map'.comp y hd_iota).congr_of_eventuallyEq hev_tr
  rw [hd_tr.fderiv]
  let V0 : E3 := Dι (eCoord 0)
  let V1 : E3 := Dι (eCoord 1)
  have hV_eq : ∀ u : E2, ambChartDeriv p q (Dι u) = (u, 0) := by
    intro u
    have h1 : (ambChartEquiv p hpos_symm : E3 →L[ℝ] E2 × ℝ)
        ((ambChartEquiv p hpos_symm).symm (u, (0 : ℝ))) = (u, 0) :=
      (ambChartEquiv p hpos_symm).apply_symm_apply (u, (0 : ℝ))
    rw [coe_ambChartEquiv] at h1
    rw [hq_eq]
    simpa [Dι] using h1
  let gp := grad3 Φ p.1
  let gp' := grad3 Φ p'.1
  let gq := grad3 Φ q
  have hV0 := hV_eq (eCoord 0)
  have hV1 := hV_eq (eCoord 1)
  rw [ambChartDeriv_apply] at hV0 hV1
  have h0_t1 : ⟪V0, frameT1 gp⟫ = 1 := by
    have := congrArg (fun w : E2 × ℝ => w.1 0) hV0; simpa [vec2, eCoord] using this
  have h0_t2 : ⟪V0, frameT2 gp⟫ = 0 := by
    have := congrArg (fun w : E2 × ℝ => w.1 1) hV0; simpa [vec2, eCoord] using this
  have h0_gq : ⟪V0, gq⟫ = 0 := by
    rw [real_inner_comm]
    have := congrArg Prod.snd hV0; simpa using this
  have h1_t1 : ⟪V1, frameT1 gp⟫ = 0 := by
    have := congrArg (fun w : E2 × ℝ => w.1 0) hV1; simpa [vec2, eCoord] using this
  have h1_t2 : ⟪V1, frameT2 gp⟫ = 1 := by
    have := congrArg (fun w : E2 × ℝ => w.1 1) hV1; simpa [vec2, eCoord] using this
  have h1_gq : ⟪V1, gq⟫ = 0 := by
    rw [real_inner_comm]
    have := congrArg Prod.snd hV1; simpa using this
  -- `(V0 × V1) × gq = ⟪V0, gq⟫ • V1 - ⟪V1, gq⟫ • V0 = 0`, so `((V0 × V1) × gq) × gq = 0`!
  have hcg : cross3 (cross3 V0 V1) gq = 0 := by
    rw [cross3_cross3, h0_gq, h1_gq, zero_smul, zero_smul, sub_self]
  have hcg2 : cross3 (cross3 (cross3 V0 V1) gq) gq = 0 := by
    rw [hcg, cross3_zero_left]
  rw [cross3_cross3, real_inner_self_eq_norm_sq] at hcg2
  have hcross_col : (‖gq‖ ^ 2) • cross3 V0 V1 = ⟪cross3 V0 V1, gq⟫ • gq :=
    (sub_eq_zero.mp hcg2).symm
  have hdot_p : ‖gq‖ ^ 2 * 1 =
      ⟪cross3 V0 V1, gq⟫ * (‖frameT1 gp‖ ^ 2 * ⟪gq, gp⟫) := by
    have h := congrArg (fun u : E3 => ⟪u, cross3 (frameT1 gp) (frameT2 gp)⟫) hcross_col
    simp only [real_inner_smul_left] at h
    rw [inner_cross3_cross3, h0_t1, h1_t2, h0_t2, h1_t1, cross3_frameT1_frameT2 gp,
      real_inner_smul_right] at h
    linarith
  let Jdet : ℝ := ⟪V0, frameT1 gp'⟫ * ⟪V1, frameT2 gp'⟫ - ⟪V0, frameT2 gp'⟫ * ⟪V1, frameT1 gp'⟫
  have hdot_p' : ‖gq‖ ^ 2 * Jdet =
      ⟪cross3 V0 V1, gq⟫ * (‖frameT1 gp'‖ ^ 2 * ⟪gq, gp'⟫) := by
    have h := congrArg (fun u : E3 => ⟪u, cross3 (frameT1 gp') (frameT2 gp')⟫) hcross_col
    simp only [real_inner_smul_left] at h
    rw [inner_cross3_cross3, cross3_frameT1_frameT2 gp', real_inner_smul_right] at h
    dsimp [Jdet]
    linarith
  have hgq_pos : 0 < ‖gq‖ ^ 2 := by
    by_contra hle
    have h0 : ‖gq‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    have hgq_zero : gq = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hp0 : 0 < ⟪gq, gp⟫ := hq_pos_p
    rw [hgq_zero, inner_zero_left] at hp0
    exact lt_irrefl 0 hp0
  have ht1p_pos : 0 < ‖frameT1 gp‖ ^ 2 := norm_sq_frameT1_pos gp
  have ht1p'_pos : 0 < ‖frameT1 gp'‖ ^ 2 := norm_sq_frameT1_pos gp'
  have hJdet_pos : 0 < Jdet := by
    have hmu_pos : 0 < ⟪cross3 V0 V1, gq⟫ := by
      have hfac_p : 0 < ‖frameT1 gp‖ ^ 2 * ⟪gq, gp⟫ := mul_pos ht1p_pos hq_pos_p
      nlinarith
    have hrhs_pos : 0 < ⟪cross3 V0 V1, gq⟫ * (‖frameT1 gp'‖ ^ 2 * ⟪gq, gp'⟫) :=
      mul_pos hmu_pos (mul_pos ht1p'_pos hq_pos_p')
    nlinarith
  let L2 : E2 →ₗ[ℝ] E2 :=
    (((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ambChartDeriv p' q)).comp Dι).toLinearMap
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_eq : LinearMap.det L2 = Jdet := by
    rw [← LinearMap.det_toMatrix B2 L2, Matrix.det_fin_two]
    have hM : ∀ i j : Fin 2,
        LinearMap.toMatrix B2 B2 L2 i j = (L2 (eCoord j)) i := by
      intro i j
      simp [B2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, eCoord]
    rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1]
    have hL2_0 : L2 (eCoord 0) = vec2 ⟪V0, frameT1 gp'⟫ ⟪V0, frameT2 gp'⟫ := by
      change ((ambChartDeriv p' q) V0).1 = _
      rw [ambChartDeriv_apply]
    have hL2_1 : L2 (eCoord 1) = vec2 ⟪V1, frameT1 gp'⟫ ⟪V1, frameT2 gp'⟫ := by
      change ((ambChartDeriv p' q) V1).1 = _
      rw [ambChartDeriv_apply]
    rw [hL2_0, hL2_1]
    simp only [vec2_zero, vec2_one, Jdet]
    ring
  rw [hdet_eq]
  exact hJdet_pos

/-! ### Ambient Smoothness Helpers (`coe`, `of_ambient`, `codRestrict`) -/

/-- The ambient inclusion `Subtype.val : RegularSurface Φ → E3` is `C^∞` (`ContMDiff`). -/
theorem contMDiff_coe_regularSurface :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : RegularSurface Φ → E3) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [extChartAt, chartAt_regularSurface, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, range_id]
  have hmem : (surfChart p p) ∈ (surfChart p).target :=
    (surfChart p).map_source (mem_surfChart_source p)
  exact ((contDiffOn_surfChart_symm_coe p).contDiffAt
    ((surfChart p).open_target.mem_nhds hmem)).contDiffWithinAt

/-- Any map `F_amb : E3 → W` that is `ContDiffOn ℝ ∞` on an open neighborhood `U ⊇ {Φ = 0}`
restricts to a `ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, W) ∞` map on `RegularSurface Φ`. -/
theorem contMDiff_of_ambient {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F_amb : E3 → W} {U : Set E3} (hU : IsOpen U)
    (hsub : ∀ p : RegularSurface Φ, p.1 ∈ U) (hF : ContDiffOn ℝ ∞ F_amb U) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, W) ∞ (fun p : RegularSurface Φ => F_amb p.1) := by
  intro p
  have hpU : p.1 ∈ U := hsub p
  have hFa : ContDiffAt ℝ ∞ F_amb p.1 := hF.contDiffAt (hU.mem_nhds hpU)
  exact hFa.contMDiffAt.comp p (contMDiff_coe_regularSurface p)

/-- Any `ContMDiff` map `φ : M → E3` landing inside `{Φ = 0}` lifts to a `ContMDiff` map
`M → RegularSurface Φ` (`codRestrict`). -/
theorem contMDiffOn_codRestrict_regularSurface
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M : Type*} [TopologicalSpace M] [ChartedSpace E' M]
    {φ : M → E3} {s : Set M} (hφ : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E3) ∞ φ s)
    (hmem : ∀ x, Φ (φ x) = 0) :
    ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E2) ∞ (fun x : M => (⟨φ x, hmem x⟩ : RegularSurface Φ)) s := by
  have hcont : ContinuousOn (fun x : M => (⟨φ x, hmem x⟩ : RegularSurface Φ)) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn)
      (fun x => hmem x.1)
  intro x hx
  let p : RegularSurface Φ := ⟨φ x, hmem x⟩
  rw [contMDiffWithinAt_iff]
  refine ⟨hcont x hx, ?_⟩
  have hproj : ContDiff ℝ ∞ (fun q : E3 => (ambChartMap p q).1) :=
    (contDiff_ambChartMap p).fst
  have hcomp := hφ x hx
  rw [contMDiffWithinAt_iff] at hcomp
  exact hproj.comp_contDiffWithinAt hcomp.2

end ChartConstruction

end HigherGenusShrinkers
