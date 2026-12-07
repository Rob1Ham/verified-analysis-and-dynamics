import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Manifold-Level Fourth-Order Lagrangian Self-Shrinker Calculus in Pure Mathlib4

Establishes the basis-free and chartwise fourth-order geometric calculus for the Hamiltonian
gradient flow of volume `∂ₜF = J∇_g div_g(JH)` on smooth compact manifolds modelled on
`Ek k := EuclideanSpace ℝ (Fin k)` immersed into `Amb N := EuclideanSpace ℝ (Fin N ⊕ Fin N) ≅ ℂᴺ`:

1. **Jet & trace operators (`gOf`, `ginvOf`, `trOf`, `perpOf`, `meanCurv`, `flowPot`, `flowVel`):**
   Defined directly in pure Mathlib4 via `fderiv ℝ`, `ContinuousLinearMap.inverse`, and the
   canonical Euclidean basis `eCoord i = EuclideanSpace.single i 1`, `projCoord i = EuclideanSpace.proj i`.
2. **Diffeomorphism & reparametrization invariance (`meanCurv_comp`, `flowPot_comp`, `flowVel_comp'`):**
   Proves that `H = tr_g (D²X)^⊥`, `div_g(JH)`, `J∇_g div_g(JH)`, and `X^⊥` are invariant under
   arbitrary `C^∞` coordinate diffeomorphisms `τ : Ek k → Ek k`.
3. **Orthogonal/conformal frame reduction (`ginvOf_proj_of_orthogonal`):**
   Collapses `ginvOf`, `perpOf`, `meanCurv`, `flowPot`, and `flowVel` to explicit finite sums with
   zero matrix-adjugate overhead whenever `⟪∂ᵢX, ∂ⱼX⟫ = δᵢⱼ dᵢ` (`dᵢ ≠ 0`).
4. **Manifold predicates, local-parametrization transfer, & unbranched covering pullback:**
   Defines `IsOrientedManifold`, `IsLagImmersionManifold`, and `IsShrinkerManifold` on `extChartAt`
   atlases, proves `isLagImmersion_and_isShrinker_of_param`, and proves
   `isLagImmersion_and_isShrinker_comp_localDiffeo` (unbranched smooth local diffeomorphisms
   pull back smooth Lagrangian self-shrinker immersions with identical constant `c`).
-/

noncomputable section

open Set Filter Finset Function
open scoped Manifold Topology ContDiff InnerProductSpace RealInnerProductSpace BigOperators

namespace HigherGenusShrinkers

/-! ## 1. Euclidean Model Space `ℝᵏ` and Ambient Kähler Space `ℂᴺ ≅ ℝᴺ ⊕ ℝᴺ` -/

/-- Model Euclidean space `ℝᵏ`. -/
abbrev Ek (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Model plane `ℝ²`. -/
abbrev E2 := Ek 2

/-- Ambient Euclidean space `ℝ³` for embedded closed surfaces `M_g ⊂ ℝ³`. -/
abbrev E3 := Ek 3

/-- Ambient Kähler space `ℂᴺ = ℝᴺ ⊕ ℝᴺ` (`Sum.inl j` = real part, `Sum.inr j` = imaginary part). -/
abbrev Amb (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- The `i`-th standard basis vector of `Ek k`. -/
abbrev eCoord {k : ℕ} (i : Fin k) : Ek k := EuclideanSpace.single i (1 : ℝ)

/-- The `i`-th coordinate projection on `Ek k` as a continuous linear functional. -/
abbrev projCoord {k : ℕ} (i : Fin k) : Ek k →L[ℝ] ℝ := EuclideanSpace.proj i

theorem sum_projCoord_smul {k : ℕ} (v : Ek k) :
    ∑ i : Fin k, (projCoord i v) • (eCoord i : Ek k) = v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v]
  simp [eCoord, projCoord]

theorem clm_expand_coord {k : ℕ} (δ : Ek k →L[ℝ] ℝ) :
    δ = ∑ l : Fin k, δ (eCoord l) • (projCoord l : Ek k →L[ℝ] ℝ) := by
  ext v
  conv_lhs => rw [← sum_projCoord_smul v]
  simp [map_sum, mul_comm]

/-- Standard complex structure `J(q, p) = (-p, q)` on `Amb N ≅ ℂᴺ` as a linear map. -/
def JLin (N : ℕ) : Amb N →ₗ[ℝ] Amb N where
  toFun v := WithLp.toLp 2 (Sum.elim (fun j => -v (Sum.inr j)) (fun j => v (Sum.inl j)))
  map_add' a b := by
    ext s
    cases s
    · simp; ring
    · simp
  map_smul' c a := by ext s; cases s <;> simp

/-- Standard complex structure `J` on `Amb N ≅ ℂᴺ` as a continuous linear map. -/
def JAmb (N : ℕ) : Amb N →L[ℝ] Amb N := LinearMap.toContinuousLinearMap (JLin N)

@[simp] theorem JAmb_inl {N : ℕ} (v : Amb N) (j : Fin N) :
    JAmb N v (Sum.inl j) = -v (Sum.inr j) := rfl

@[simp] theorem JAmb_inr {N : ℕ} (v : Amb N) (j : Fin N) :
    JAmb N v (Sum.inr j) = v (Sum.inl j) := rfl

theorem JAmb_sq {N : ℕ} (v : Amb N) : JAmb N (JAmb N v) = -v := by
  ext s; cases s <;> simp

theorem inner_JAmb_JAmb {N : ℕ} (u v : Amb N) : ⟪JAmb N u, JAmb N v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, JAmb_inl, JAmb_inr, RCLike.inner_apply,
    conj_trivial, neg_mul_neg]
  exact add_comm _ _

theorem inner_JAmb_left {N : ℕ} (u v : Amb N) : ⟪JAmb N u, v⟫ = -⟪u, JAmb N v⟫ := by
  rw [← inner_JAmb_JAmb (JAmb N u) v, JAmb_sq]
  simp [inner_neg_left]

theorem inner_JAmb_self {N : ℕ} (u : Amb N) : ⟪JAmb N u, u⟫ = 0 := by
  have h := inner_JAmb_left u u
  rw [real_inner_comm u (JAmb N u)] at h
  rw [real_inner_comm]
  linarith

/-! ## 2. Jet Geometry: Metric `gOf`, Inverse `ginvOf`, Trace `trOf`, `meanCurv`, `flowPot`, `flowVel` -/

section JetGeometry

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Type of second Fréchet derivatives `D²X(y)` carrying Mathlib's canonical operator norm. -/
abbrev HessType (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  type_of% (fderiv ℝ (fun _ : Ek k => (0 : Ek k →L[ℝ] V)) 0)

/-- Induced Riemannian metric `g(a, b) = ⟪L a, L b⟫` of `L : Ek k →L[ℝ] V`. -/
def gOf (L : Ek k →L[ℝ] V) : Ek k →L[ℝ] (Ek k →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Ek k) V ℝ).flip L).comp
    ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).comp L)

@[simp] theorem gOf_apply (L : Ek k →L[ℝ] V) (a b : Ek k) : gOf L a b = ⟪L a, L b⟫ := rfl

/-- Inverse metric `g⁻¹ : (Ek k)* →L[ℝ] Ek k`. -/
def ginvOf (L : Ek k →L[ℝ] V) : (Ek k →L[ℝ] ℝ) →L[ℝ] Ek k :=
  ContinuousLinearMap.inverse (gOf L)

/-- Metric trace `gⁱʲ B(eᵢ, eⱼ) = ∑ᵢ B(eᵢ, g⁻¹(dxᵢ))`. -/
def trOf {W : Type*} [AddCommMonoid W] (L : Ek k →L[ℝ] V) (B : Ek k → Ek k → W) : W :=
  ∑ i : Fin k, B (eCoord i) (ginvOf L (projCoord i))

/-- Normal projection `v^⊥ = v - L(g⁻¹ ⟪v, L ·⟫)`. -/
def perpOf (L : Ek k →L[ℝ] V) (v : V) : V :=
  v - L (ginvOf L (((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) v).comp L))

/-- Mean curvature vector from 2-jet `(L, Q)`: `H = tr_g Q^⊥`. -/
def HOf (L : Ek k →L[ℝ] V) (Q : HessType V k) : V :=
  trOf L fun a c => perpOf L (Q a c)

/-- `HOf` uncurried on `(Ek k →L[ℝ] V) × HessType V k`. -/
def HOfP (p : (Ek k →L[ℝ] V) × HessType V k) : V := HOf p.1 p.2

/-- Mean curvature vector `H(y) = tr_g (D²X(y))^⊥` of an immersion `X : Ek k → V`. -/
def meanCurv (X : Ek k → V) (y : Ek k) : V :=
  HOf (fderiv ℝ X y) (fderiv ℝ (fderiv ℝ X) y)

/-- Scalar divergence potential `div_g(JH)(y) = gⁱʲ ⟪∂ᵢ(JH)(y), ∂ⱼX(y)⟫`. -/
def flowPot (J : V →L[ℝ] V) (X : Ek k → V) (y : Ek k) : ℝ :=
  trOf (fderiv ℝ X y) fun a c =>
    ⟪fderiv ℝ (fun z => J (meanCurv X z)) y a, fderiv ℝ X y c⟫

/-- Fourth-order flow velocity `J∇_g div_g(JH)(y)`. -/
def flowVel (J : V →L[ℝ] V) (X : Ek k → V) (y : Ek k) : V :=
  J (fderiv ℝ X y (ginvOf (fderiv ℝ X y) (fderiv ℝ (flowPot J X) y)))

theorem gOf_injective {L : Ek k →L[ℝ] V} (hL : Function.Injective L) :
    Function.Injective (gOf L) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h := congrArg (fun f => f u) hu
  simp only [gOf_apply, zero_apply, inner_self_eq_zero] at h
  exact hL (by rw [h, map_zero])

/-- Continuous linear equivalence `gEquiv : Ek k ≃L[ℝ] (Ek k →L[ℝ] ℝ)` when `L` is injective. -/
def gEquiv (L : Ek k →L[ℝ] V) (hL : Function.Injective L) : Ek k ≃L[ℝ] (Ek k →L[ℝ] ℝ) :=
  (LinearMap.linearEquivOfInjective (gOf L : Ek k →ₗ[ℝ] (Ek k →L[ℝ] ℝ)) (gOf_injective hL)
    (by
      rw [← (LinearMap.toContinuousLinearMap :
        Module.Dual ℝ (Ek k) ≃ₗ[ℝ] (Ek k →L[ℝ] ℝ)).finrank_eq, Subspace.dual_finrank_eq]
      )).toContinuousLinearEquiv

theorem coe_gEquiv {L : Ek k →L[ℝ] V} (hL : Function.Injective L) :
    (gEquiv L hL : Ek k →L[ℝ] (Ek k →L[ℝ] ℝ)) = gOf L :=
  ContinuousLinearMap.ext fun _ => rfl

theorem gOf_ginvOf {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (ξ : Ek k →L[ℝ] ℝ) :
    gOf L (ginvOf L ξ) = ξ := by
  rw [ginvOf, ← coe_gEquiv hL, ContinuousLinearMap.inverse_equiv]
  exact (gEquiv L hL).apply_symm_apply ξ

theorem ginvOf_gOf {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (a : Ek k) :
    ginvOf L (gOf L a) = a := by
  apply gOf_injective hL
  rw [gOf_ginvOf hL]

theorem inner_ginvOf {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (ξ : Ek k →L[ℝ] ℝ) (a : Ek k) :
    ⟪L (ginvOf L ξ), L a⟫ = ξ a := by
  rw [← gOf_apply, gOf_ginvOf hL]

theorem inner_perpOf_tangent {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (v : V) (a : Ek k) :
    ⟪perpOf L v, L a⟫ = 0 := by
  rw [perpOf, inner_sub_left, inner_ginvOf hL]
  simp

theorem contDiff_gOf :
    ContDiff ℝ ∞ (gOf : (Ek k →L[ℝ] V) → Ek k →L[ℝ] (Ek k →L[ℝ] ℝ)) := by
  have h1 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Ek k →L[ℝ] V)
    (F := (V →L[ℝ] ℝ) →L[ℝ] Ek k →L[ℝ] ℝ) (n := ∞)
    ((ContinuousLinearMap.compL ℝ (Ek k) V ℝ).flip)
  have h2 := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Ek k →L[ℝ] V)
    (F := Ek k →L[ℝ] V →L[ℝ] ℝ) (n := ∞)
    ((ContinuousLinearMap.compL ℝ (Ek k) V (V →L[ℝ] ℝ)) (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))
  exact h1.clm_comp h2

theorem contDiffAt_ginvOf {L : Ek k →L[ℝ] V} (hL : Function.Injective L) :
    ContDiffAt ℝ ∞ (ginvOf : (Ek k →L[ℝ] V) → (Ek k →L[ℝ] ℝ) →L[ℝ] Ek k) L := by
  have h0 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (gEquiv L hL)
  rw [coe_gEquiv hL] at h0
  exact h0.comp L contDiff_gOf.contDiffAt

theorem contDiffAt_HOfP {p : (Ek k →L[ℝ] V) × HessType V k} (hL : Function.Injective p.1) :
    ContDiffAt ℝ ∞ HOfP p := by
  have hG : ContDiffAt ℝ ∞ (fun q : (Ek k →L[ℝ] V) × HessType V k => ginvOf q.1) p :=
    (contDiffAt_ginvOf hL).comp p contDiffAt_fst
  have hterm : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun q : (Ek k →L[ℝ] V) × HessType V k =>
      q.2 (eCoord i) (ginvOf q.1 (projCoord i))) p := fun i =>
    (contDiffAt_snd.clm_apply contDiffAt_const).clm_apply (hG.clm_apply contDiffAt_const)
  have hperp : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun q : (Ek k →L[ℝ] V) × HessType V k =>
      perpOf q.1 (q.2 (eCoord i) (ginvOf q.1 (projCoord i)))) p := fun i => by
    have hin : ContDiffAt ℝ ∞ (fun q : (Ek k →L[ℝ] V) × HessType V k =>
        ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)
          (q.2 (eCoord i) (ginvOf q.1 (projCoord i)))).comp q.1) p :=
      ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).contDiff.contDiffAt.comp p (hterm i)).clm_comp
        contDiffAt_fst
    exact (hterm i).sub (contDiffAt_fst.clm_apply (hG.clm_apply hin))
  have h := ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => hperp i
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun _ => ?_)
  simp [HOfP, HOf, trOf]

/-! ### Orthogonal / Conformal Frame Evaluation Formulas -/

/-- If the coordinate tangent vectors `L (eCoord i)` are pairwise orthogonal with squared lengths
`d i ≠ 0`, then `L` is injective and `ginvOf L (projCoord i) = (d i)⁻¹ • eCoord i`. -/
theorem injective_of_orthogonal {L : Ek k →L[ℝ] V} {d : Fin k → ℝ}
    (horth : ∀ i j : Fin k, ⟪L (eCoord i), L (eCoord j)⟫ = if i = j then d i else 0)
    (hd : ∀ i : Fin k, d i ≠ 0) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext i
  have h0 : ⟪L v, L (eCoord i)⟫ = 0 := by rw [hv, inner_zero_left]
  conv_lhs at h0 => rw [← sum_projCoord_smul v]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, horth, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, projCoord, PiLp.proj_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_right (hd i)

theorem ginvOf_proj_of_orthogonal {L : Ek k →L[ℝ] V} {d : Fin k → ℝ}
    (horth : ∀ i j : Fin k, ⟪L (eCoord i), L (eCoord j)⟫ = if i = j then d i else 0)
    (hd : ∀ i : Fin k, d i ≠ 0) (i : Fin k) :
    ginvOf L (projCoord i) = (d i)⁻¹ • eCoord i := by
  have hL := injective_of_orthogonal horth hd
  apply gOf_injective hL
  rw [gOf_ginvOf hL]
  ext v
  conv_lhs => rw [← sum_projCoord_smul v]
  conv_rhs => rw [← sum_projCoord_smul v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [smul_apply, gOf_apply, horth, projCoord, eCoord, PiLp.proj_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp [inv_mul_cancel₀ (hd i)]
  · simp [hij]

theorem ginvOf_apply_of_orthogonal {L : Ek k →L[ℝ] V} {d : Fin k → ℝ}
    (horth : ∀ i j : Fin k, ⟪L (eCoord i), L (eCoord j)⟫ = if i = j then d i else 0)
    (hd : ∀ i : Fin k, d i ≠ 0) (ξ : Ek k →L[ℝ] ℝ) :
    ginvOf L ξ = ∑ i : Fin k, ((d i)⁻¹ * ξ (eCoord i)) • eCoord i := by
  conv_lhs => rw [clm_expand_coord ξ]
  simp only [map_sum, map_smul, ginvOf_proj_of_orthogonal horth hd, smul_smul, mul_comm]

theorem perpOf_of_orthogonal {L : Ek k →L[ℝ] V} {d : Fin k → ℝ}
    (horth : ∀ i j : Fin k, ⟪L (eCoord i), L (eCoord j)⟫ = if i = j then d i else 0)
    (hd : ∀ i : Fin k, d i ≠ 0) (v : V) :
    perpOf L v = v - ∑ i : Fin k, ((d i)⁻¹ * ⟪v, L (eCoord i)⟫) • L (eCoord i) := by
  rw [perpOf, ginvOf_apply_of_orthogonal horth hd]
  simp [map_sum, map_smul]

/-! ### Reparametrization Invariance of `trOf`, `perpOf`, `meanCurv`, `flowPot`, and `flowVel` -/

theorem sum_frame_eq {ι : Type*} [Fintype ι] (c : ι → Ek k) (δ : ι → Ek k →L[ℝ] ℝ)
    (hcd : ∀ v : Ek k, ∑ i : ι, δ i v • c i = v) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : Ek k →ₗ[ℝ] Ek k →ₗ[ℝ] W) (w : (Ek k →L[ℝ] ℝ) →ₗ[ℝ] Ek k) :
    ∑ i : ι, B (c i) (w (δ i)) = ∑ l : Fin k, B (eCoord l) (w (projCoord l)) := by
  have h1 : ∀ l : Fin k, B (eCoord l) (w (projCoord l)) =
      ∑ i : ι, δ i (eCoord l) • B (c i) (w (projCoord l)) := by
    intro l
    conv_lhs => rw [← hcd (eCoord l)]
    simp [map_sum, map_smul]
  have h2 : ∀ i : ι, B (c i) (w (δ i)) =
      ∑ l : Fin k, δ i (eCoord l) • B (c i) (w (projCoord l)) := by
    intro i
    conv_lhs => rw [clm_expand_coord (δ i)]
    simp [map_sum, map_smul]
  simp only [h1, h2]
  exact Finset.sum_comm

theorem apply_ginvOf_comp {L : Ek k →L[ℝ] V} (hL : Function.Injective L)
    (T : Ek k ≃L[ℝ] Ek k) (ξ : Ek k →L[ℝ] ℝ) :
    T (ginvOf (L.comp (T : Ek k →L[ℝ] Ek k)) ξ) =
      ginvOf L (ξ.comp (T.symm : Ek k →L[ℝ] Ek k)) := by
  apply gOf_injective hL
  rw [gOf_ginvOf hL]
  ext a
  have hLT : Function.Injective (L.comp (T : Ek k →L[ℝ] Ek k)) := hL.comp T.injective
  have h := congrArg (fun f => f (T.symm a)) (gOf_ginvOf hLT ξ)
  simp only [gOf_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    T.apply_symm_apply] at h
  simpa using h

theorem trOf_comp_equiv {L : Ek k →L[ℝ] V} (hL : Function.Injective L)
    (T : Ek k ≃L[ℝ] Ek k) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : Ek k →ₗ[ℝ] Ek k →ₗ[ℝ] W) :
    trOf (L.comp (T : Ek k →L[ℝ] Ek k)) (fun a c => B (T a) (T c)) =
      trOf L (fun a c => B a c) := by
  simp only [trOf, apply_ginvOf_comp hL T]
  refine sum_frame_eq (fun i : Fin k => T (eCoord i))
    (fun i : Fin k => (projCoord i).comp (T.symm : Ek k →L[ℝ] Ek k)) (fun v => ?_) B
    (ginvOf L : (Ek k →L[ℝ] ℝ) →ₗ[ℝ] Ek k)
  have := congrArg T (sum_projCoord_smul (T.symm v))
  simpa [map_sum, map_smul] using this

theorem perpOf_comp_equiv {L : Ek k →L[ℝ] V} (hL : Function.Injective L)
    (T : Ek k ≃L[ℝ] Ek k) (v : V) :
    perpOf (L.comp (T : Ek k →L[ℝ] Ek k)) v = perpOf L v := by
  simp only [perpOf, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [apply_ginvOf_comp hL T]
  congr 3
  ext a
  simp

theorem perpOf_apply_self {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (a : Ek k) :
    perpOf L (L a) = 0 := by
  have h : ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) (L a)).comp L = gOf L a := rfl
  rw [perpOf, h, ginvOf_gOf hL, sub_self]

theorem perpOf_add (L : Ek k →L[ℝ] V) (v w : V) :
    perpOf L (v + w) = perpOf L v + perpOf L w := by
  simp only [perpOf, map_add, ContinuousLinearMap.add_comp]
  abel

theorem perpOf_smul (L : Ek k →L[ℝ] V) (r : ℝ) (v : V) :
    perpOf L (r • v) = r • perpOf L v := by
  simp only [perpOf, map_smul, ContinuousLinearMap.smul_comp, smul_sub]

/-- `perpOf L` packaged as an `ℝ`-linear map. -/
def perpLin (L : Ek k →L[ℝ] V) : V →ₗ[ℝ] V where
  toFun := perpOf L
  map_add' := perpOf_add L
  map_smul' := perpOf_smul L

theorem HOf_comp_equiv {L : Ek k →L[ℝ] V} (hL : Function.Injective L) (T : Ek k ≃L[ℝ] Ek k)
    (Q Q' : HessType V k) (S : Ek k → Ek k → Ek k)
    (hQ : ∀ a c, Q' a c = Q (T a) (T c) + L (S a c)) :
    HOf (L.comp (T : Ek k →L[ℝ] Ek k)) Q' = HOf L Q := by
  have hB : ∀ a c, perpOf (L.comp (T : Ek k →L[ℝ] Ek k)) (Q' a c) =
      ((Q : Ek k →L[ℝ] Ek k →L[ℝ] V).toLinearMap₁₂.compr₂ (perpLin L)) (T a) (T c) :=
    fun a c => by
      rw [perpOf_comp_equiv hL T, hQ, perpOf_add, perpOf_apply_self hL, add_zero]
      rfl
  have hB' : ∀ a c, perpOf L (Q a c) =
      ((Q : Ek k →L[ℝ] Ek k →L[ℝ] V).toLinearMap₁₂.compr₂ (perpLin L)) a c := fun _ _ => rfl
  simp only [HOf, hB, hB']
  exact trOf_comp_equiv hL T _

theorem differentiableAt_J_meanCurv (J : V →L[ℝ] V) {X : Ek k → V} {y : Ek k}
    (hX : ContDiffAt ℝ ∞ X y) (hinj : Function.Injective (fderiv ℝ X y)) :
    DifferentiableAt ℝ (fun v => J (meanCurv X v)) y := by
  have h1 := hX.fderiv_right (m := ∞) le_rfl
  have h2 := h1.fderiv_right (m := ∞) le_rfl
  have hH := contDiffAt_HOfP (V := V) (k := k)
    (p := (fderiv ℝ X y, fderiv ℝ (fderiv ℝ X) y)) hinj
  have hc := ContDiffAt.comp (g := HOfP) (f := fun v => (fderiv ℝ X v, fderiv ℝ (fderiv ℝ X) v))
    y hH (h1.prodMk h2)
  have e : (fun v => J (meanCurv X v)) =
      ⇑J ∘ (HOfP ∘ fun v => (fderiv ℝ X v, fderiv ℝ (fderiv ℝ X) v)) := rfl
  rw [e]
  exact (J.contDiff.contDiffAt.comp y hc).differentiableAt (by simp)

theorem fderiv_comp_eventually {X : Ek k → V} {τ : Ek k → Ek k} {N : Set (Ek k)}
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hX : ∀ z ∈ N, ContDiffAt ℝ ∞ X (τ z))
    {z : Ek k} (hz : z ∈ N) :
    fderiv ℝ (X ∘ τ) =ᶠ[𝓝 z] fun w => (fderiv ℝ X (τ w)).comp (fderiv ℝ τ w) := by
  filter_upwards [hN.mem_nhds hz] with w hw
  exact fderiv_comp w ((hX w hw).differentiableAt (by simp))
    ((hτ.contDiffAt (hN.mem_nhds hw)).differentiableAt (by simp))

theorem fderiv_fderiv_comp_apply {X : Ek k → V} {τ : Ek k → Ek k} {N : Set (Ek k)}
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N) (hX : ∀ z ∈ N, ContDiffAt ℝ ∞ X (τ z))
    {z : Ek k} (hz : z ∈ N) (a c : Ek k) :
    fderiv ℝ (fderiv ℝ (X ∘ τ)) z a c =
      fderiv ℝ (fderiv ℝ X) (τ z) (fderiv ℝ τ z a) (fderiv ℝ τ z c) +
        fderiv ℝ X (τ z) (fderiv ℝ (fderiv ℝ τ) z a c) := by
  have hτz := hτ.contDiffAt (hN.mem_nhds hz)
  have hτd := hτz.differentiableAt (by simp)
  have hDX := ((hX z hz).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hDτ := (hτz.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hA := hDX.hasFDerivAt.comp z hτd.hasFDerivAt
  have h : HasFDerivAt (fun w => (fderiv ℝ X (τ w)).comp (fderiv ℝ τ w)) _ z :=
    hA.clm_comp hDτ.hasFDerivAt
  rw [(fderiv_comp_eventually hN hτ hX hz).fderiv_eq, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  abel

theorem meanCurv_comp {X : Ek k → V} {τ : Ek k → Ek k} {N : Set (Ek k)} (hN : IsOpen N)
    (hτ : ContDiffOn ℝ ∞ τ N)
    (hτinv : ∀ z ∈ N, ∃ e : Ek k ≃L[ℝ] Ek k, (e : Ek k →L[ℝ] Ek k) = fderiv ℝ τ z)
    (hX : ∀ z ∈ N, ContDiffAt ℝ ∞ X (τ z))
    (hinj : ∀ z ∈ N, Function.Injective (fderiv ℝ X (τ z))) {z : Ek k} (hz : z ∈ N) :
    meanCurv (X ∘ τ) z = meanCurv X (τ z) := by
  obtain ⟨e, he⟩ := hτinv z hz
  have hL : fderiv ℝ (X ∘ τ) z = (fderiv ℝ X (τ z)).comp (e : Ek k →L[ℝ] Ek k) := by
    rw [(fderiv_comp_eventually hN hτ hX hz).self_of_nhds, he]
  rw [meanCurv, hL]
  refine HOf_comp_equiv (hinj z hz) e _ _ (fun a c => fderiv ℝ (fderiv ℝ τ) z a c) fun a c => ?_
  rw [fderiv_fderiv_comp_apply hN hτ hX hz, ← he]
  rfl

theorem flowPot_comp (J : V →L[ℝ] V) {X : Ek k → V} {τ : Ek k → Ek k} {N : Set (Ek k)}
    (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N)
    (hτinv : ∀ z ∈ N, ∃ e : Ek k ≃L[ℝ] Ek k, (e : Ek k →L[ℝ] Ek k) = fderiv ℝ τ z)
    (hX : ∀ z ∈ N, ContDiffAt ℝ ∞ X (τ z))
    (hinj : ∀ z ∈ N, Function.Injective (fderiv ℝ X (τ z))) {z : Ek k} (hz : z ∈ N) :
    flowPot J (X ∘ τ) z = flowPot J X (τ z) := by
  obtain ⟨e, he⟩ := hτinv z hz
  have hτd := (hτ.contDiffAt (hN.mem_nhds hz)).differentiableAt (by simp)
  have hL : fderiv ℝ (X ∘ τ) z = (fderiv ℝ X (τ z)).comp (e : Ek k →L[ℝ] Ek k) := by
    rw [(fderiv_comp_eventually hN hτ hX hz).self_of_nhds, he]
  have hev : (fun w => J (meanCurv (X ∘ τ) w)) =ᶠ[𝓝 z] (fun v => J (meanCurv X v)) ∘ τ := by
    filter_upwards [hN.mem_nhds hz] with w hw
    simp only [Function.comp_apply, meanCurv_comp hN hτ hτinv hX hinj hw]
  have hM : fderiv ℝ (fun w => J (meanCurv (X ∘ τ) w)) z =
      (fderiv ℝ (fun v => J (meanCurv X v)) (τ z)).comp (e : Ek k →L[ℝ] Ek k) := by
    rw [hev.fderiv_eq, fderiv_comp z (differentiableAt_J_meanCurv J (hX z hz) (hinj z hz)) hτd, he]
  set M := fderiv ℝ (fun v => J (meanCurv X v)) (τ z)
  set L := fderiv ℝ X (τ z)
  let B : Ek k →ₗ[ℝ] Ek k →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a c => ⟪M a, L c⟫)
    (fun a a' c => by simp [inner_add_left]) (fun r a c => by simp [inner_smul_left])
    (fun a c c' => by simp [inner_add_right]) (fun r a c => by simp [inner_smul_right])
  have h := trOf_comp_equiv (hinj z hz) e B
  simp only [flowPot, hL, hM]
  exact h

theorem contDiffOn_meanCurv {X : Ek k → V} {S : Set (Ek k)} (hS : IsOpen S)
    (hX : ContDiffOn ℝ ∞ X S) (hinj : ∀ y ∈ S, Function.Injective (fderiv ℝ X y)) :
    ContDiffOn ℝ ∞ (meanCurv X) S := by
  intro y hy
  have hXy := hX.contDiffAt (hS.mem_nhds hy)
  have h1 := hXy.fderiv_right (m := ∞) le_rfl
  have h2 := h1.fderiv_right (m := ∞) le_rfl
  have hH := contDiffAt_HOfP (V := V) (k := k)
    (p := (fderiv ℝ X y, fderiv ℝ (fderiv ℝ X) y)) (hinj y hy)
  exact (ContDiffAt.comp (g := HOfP)
    (f := fun v => (fderiv ℝ X v, fderiv ℝ (fderiv ℝ X) v)) y hH (h1.prodMk h2)).contDiffWithinAt

theorem contDiffOn_flowPot (J : V →L[ℝ] V) {X : Ek k → V} {S : Set (Ek k)} (hS : IsOpen S)
    (hX : ContDiffOn ℝ ∞ X S) (hinj : ∀ y ∈ S, Function.Injective (fderiv ℝ X y)) :
    ContDiffOn ℝ ∞ (flowPot J X) S := by
  have hJH : ContDiffOn ℝ ∞ (fun z => J (meanCurv X z)) S :=
    J.contDiff.comp_contDiffOn (contDiffOn_meanCurv hS hX hinj)
  have hD := hJH.fderiv_of_isOpen hS (m := ∞) le_rfl
  have hDX := hX.fderiv_of_isOpen hS (m := ∞) le_rfl
  intro y hy
  have hG : ContDiffAt ℝ ∞ (fun z => ginvOf (fderiv ℝ X z)) y :=
    (contDiffAt_ginvOf (hinj y hy)).comp y (hDX.contDiffAt (hS.mem_nhds hy))
  have hterm : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun z =>
      ⟪fderiv ℝ (fun w => J (meanCurv X w)) z (eCoord i),
        fderiv ℝ X z (ginvOf (fderiv ℝ X z) (projCoord i))⟫) y := fun i =>
    ((hD.contDiffAt (hS.mem_nhds hy)).clm_apply contDiffAt_const).inner ℝ
      ((hDX.contDiffAt (hS.mem_nhds hy)).clm_apply (hG.clm_apply contDiffAt_const))
  have h := ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => hterm i
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => ?_)).contDiffWithinAt
  simp [flowPot, trOf]

/-- **Diffeomorphism invariance of `flowVel J X = J∇_g div_g(JH)`**. -/
theorem flowVel_comp' (J : V →L[ℝ] V) {X : Ek k → V} {S : Set (Ek k)} (hS : IsOpen S)
    (hX : ContDiffOn ℝ ∞ X S) (hinj : ∀ y ∈ S, Function.Injective (fderiv ℝ X y))
    {τ : Ek k → Ek k} {N : Set (Ek k)} (hN : IsOpen N) (hτ : ContDiffOn ℝ ∞ τ N)
    (hτinv : ∀ z ∈ N, ∃ e : Ek k ≃L[ℝ] Ek k, (e : Ek k →L[ℝ] Ek k) = fderiv ℝ τ z)
    (hmaps : MapsTo τ N S) {z : Ek k} (hz : z ∈ N) :
    flowVel J (X ∘ τ) z = flowVel J X (τ z) := by
  obtain ⟨e, he⟩ := hτinv z hz
  have hτd := (hτ.contDiffAt (hN.mem_nhds hz)).differentiableAt (by simp)
  have hX' : ∀ w ∈ N, ContDiffAt ℝ ∞ X (τ w) := fun w hw => hX.contDiffAt (hS.mem_nhds (hmaps hw))
  have hinj' : ∀ w ∈ N, Function.Injective (fderiv ℝ X (τ w)) := fun _ hw => hinj _ (hmaps hw)
  have hpot : DifferentiableAt ℝ (flowPot J X) (τ z) :=
    ((contDiffOn_flowPot J hS hX hinj).contDiffAt (hS.mem_nhds (hmaps hz))).differentiableAt
      (by simp)
  have hL : fderiv ℝ (X ∘ τ) z = (fderiv ℝ X (τ z)).comp (e : Ek k →L[ℝ] Ek k) := by
    rw [(fderiv_comp_eventually hN hτ hX' hz).self_of_nhds, he]
  have hev : flowPot J (X ∘ τ) =ᶠ[𝓝 z] flowPot J X ∘ τ := by
    filter_upwards [hN.mem_nhds hz] with w hw
    exact flowPot_comp J hN hτ hτinv hX' hinj' hw
  have hD : fderiv ℝ (flowPot J (X ∘ τ)) z =
      (fderiv ℝ (flowPot J X) (τ z)).comp (e : Ek k →L[ℝ] Ek k) := by
    rw [hev.fderiv_eq, fderiv_comp z hpot hτd, he]
  simp only [flowVel, hL, hD, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [apply_ginvOf_comp (hinj' z hz) e]
  congr 3
  ext a
  simp

end JetGeometry

/-! ## 3. Manifold-Level Orientation, Lagrangian Immersion, Shrinker, and Covering Pullback -/

section ManifoldLevel

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ek k) M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Extended chart at `z : M`. -/
abbrev mChart (k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Ek k) M] (z : M) :
    PartialEquiv M (Ek k) := extChartAt 𝓘(ℝ, Ek k) z

/-- Coordinate representation of `F : M → V` in `mChart k z`. -/
def mChartRep (k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Ek k) M]
    (F : M → V) (z : M) : Ek k → V := F ∘ (mChart k z).symm

/-- Overlap of `mChart k z` and `mChart k w` in `z`-coordinates. -/
def mOverlap (k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Ek k) M] (z w : M) :
    Set (Ek k) := (mChart k z).target ∩ (mChart k z).symm ⁻¹' (mChart k w).source

/-- Transition map `φ_w ∘ φ_z⁻¹` from `z`-coordinates to `w`-coordinates. -/
def mTransition (k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Ek k) M] (z w : M) :
    Ek k → Ek k := mChart k w ∘ (mChart k z).symm

/-- An oriented manifold: every chart overlap transition has positive Jacobian determinant. -/
def IsOrientedManifold (k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Ek k) M] : Prop :=
  Nonempty M ∧ ∀ (z w : M), ∀ y ∈ mOverlap k z w,
    0 < LinearMap.det (fderiv ℝ (mTransition k z w) y).toLinearMap

variable (k) in
/-- Smooth Lagrangian immersion `F : M → V` on a `C^∞` manifold `M` modelled on `Ek k`. -/
structure IsLagImmersionManifold (J : V →L[ℝ] V) (F : M → V) : Prop where
  smooth : ∀ z : M, ContDiffOn ℝ ∞ (mChartRep k F z) (mChart k z).target
  inj : ∀ z : M, ∀ y ∈ (mChart k z).target, Function.Injective (fderiv ℝ (mChartRep k F z) y)
  lag : ∀ z : M, ∀ y ∈ (mChart k z).target, ∀ a b : Ek k,
    ⟪J (fderiv ℝ (mChartRep k F z) y a), fderiv ℝ (mChartRep k F z) y b⟫ = 0

variable (k) in
/-- Self-shrinker `F : M → V` with constant `c` (`J∇_g div_g(JH) = -c F^⊥` in every chart). -/
def IsShrinkerManifold (J : V →L[ℝ] V) (F : M → V) (c : ℝ) : Prop :=
  ∀ z : M, ∀ y ∈ (mChart k z).target,
    flowVel J (mChartRep k F z) y =
      -c • perpOf (fderiv ℝ (mChartRep k F z) y) (mChartRep k F z y)

theorem exists_equiv_of_injective_endo {f : Ek k →L[ℝ] Ek k} (hf : Function.Injective f) :
    ∃ e : Ek k ≃L[ℝ] Ek k, (e : Ek k →L[ℝ] Ek k) = f :=
  ⟨(LinearEquiv.ofInjectiveEndo (f : Ek k →ₗ[ℝ] Ek k) hf).toContinuousLinearEquiv, by
    ext a; rfl⟩

section WithSmoothManifold

variable [IsManifold 𝓘(ℝ, Ek k) ∞ M]

/-- **From local `C^∞` parametrizations covering `M` to all manifold charts.** -/
theorem isLagImmersion_and_isShrinker_of_param {J : V →L[ℝ] V} {F : M → V} {c : ℝ}
    (hFs : ContMDiff 𝓘(ℝ, Ek k) 𝓘(ℝ, V) ∞ F)
    (hpar : ∀ p : M, ∃ (U : Set (Ek k)) (φ : Ek k → M) (X : Ek k → V) (y₀ : Ek k),
      IsOpen U ∧ y₀ ∈ U ∧ φ y₀ = p ∧ ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ φ U ∧
      (∀ y ∈ U, F (φ y) = X y) ∧ ContDiffOn ℝ ∞ X U ∧
      (∀ y ∈ U, Function.Injective (fderiv ℝ X y)) ∧
      (∀ y ∈ U, ∀ a b, ⟪J (fderiv ℝ X y a), fderiv ℝ X y b⟫ = 0) ∧
      (∀ y ∈ U, flowVel J X y = -c • perpOf (fderiv ℝ X y) (X y))) :
    IsLagImmersionManifold k J F ∧ IsShrinkerManifold k J F c := by
  have hsmooth : ∀ z : M, ContDiffOn ℝ ∞ (mChartRep k F z) (mChart k z).target := fun z =>
    (hFs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Ek k)) (n := ∞) z)).contDiffOn
  have key : ∀ (z : M) (y₁ : Ek k), y₁ ∈ (mChart k z).target →
      ∃ (N : Set (Ek k)) (κ : Ek k → Ek k) (X : Ek k → V) (y₀ : Ek k) (e : Ek k ≃L[ℝ] Ek k),
        IsOpen N ∧ y₀ ∈ N ∧ κ y₀ = y₁ ∧ ContDiffOn ℝ ∞ κ N ∧ MapsTo κ N (mChart k z).target ∧
        (∀ y ∈ N, ∃ e' : Ek k ≃L[ℝ] Ek k, (e' : Ek k →L[ℝ] Ek k) = fderiv ℝ κ y) ∧
        (∀ y ∈ N, X y = mChartRep k F z (κ y)) ∧
        fderiv ℝ X y₀ = (fderiv ℝ (mChartRep k F z) y₁).comp (e : Ek k →L[ℝ] Ek k) ∧
        Function.Injective (fderiv ℝ X y₀) ∧
        (∀ a b, ⟪J (fderiv ℝ X y₀ a), fderiv ℝ X y₀ b⟫ = 0) ∧
        flowVel J X y₀ = -c • perpOf (fderiv ℝ X y₀) (X y₀) := by
    intro z y₁ hy₁
    obtain ⟨U, φ, X, y₀, hU, hy₀, hφy₀, hφ, hFX, hX, hXinj, hXlag, hXS⟩ :=
      hpar ((mChart k z).symm y₁)
    let N := U ∩ φ ⁻¹' (mChart k z).source
    let κ : Ek k → Ek k := fun y => mChart k z (φ y)
    have hN : IsOpen N :=
      hφ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := 𝓘(ℝ, Ek k)) z)
    have hmaps_src : MapsTo φ N (chartAt (Ek k) z).source := by
      intro y hy
      have h := hy.2
      rwa [Set.mem_preimage, extChartAt_source] at h
    have hκ : ContDiffOn ℝ ∞ κ N :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := z)).comp
        (hφ.mono inter_subset_left) hmaps_src).contDiffOn
    have hκmaps : MapsTo κ N (mChart k z).target := fun y hy => (mChart k z).map_source hy.2
    have heq : ∀ y ∈ N, X y = mChartRep k F z (κ y) := by
      intro y hy
      simp only [mChartRep, κ, Function.comp_apply]
      rw [(mChart k z).left_inv hy.2, hFX y hy.1]
    have hder : ∀ y ∈ N, ∃ e' : Ek k ≃L[ℝ] Ek k,
        (e' : Ek k →L[ℝ] Ek k) = fderiv ℝ κ y ∧
        fderiv ℝ X y = (fderiv ℝ (mChartRep k F z) (κ y)).comp (e' : Ek k →L[ℝ] Ek k) := by
      intro y hy
      have hdκ : DifferentiableAt ℝ κ y :=
        (hκ.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
      have hdr : DifferentiableAt ℝ (mChartRep k F z) (κ y) :=
        ((hsmooth z).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, Ek k)) z).mem_nhds
          (hκmaps hy))).differentiableAt (by simp)
      have hev : X =ᶠ[𝓝 y] mChartRep k F z ∘ κ := by
        filter_upwards [hN.mem_nhds hy] with w hw using heq w hw
      have hchain : fderiv ℝ X y = (fderiv ℝ (mChartRep k F z) (κ y)).comp (fderiv ℝ κ y) := by
        rw [hev.fderiv_eq, (hdr.hasFDerivAt.comp y hdκ.hasFDerivAt).fderiv]
      have hinjκ : Function.Injective (fderiv ℝ κ y) := by
        intro a b hab
        apply hXinj y hy.1
        rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
      obtain ⟨e', he'⟩ := exists_equiv_of_injective_endo hinjκ
      exact ⟨e', he', by rw [he']; exact hchain⟩
    have hy₀N : y₀ ∈ N := by
      refine ⟨hy₀, ?_⟩
      rw [Set.mem_preimage, hφy₀]
      exact (mChart k z).map_target hy₁
    have hκy₀ : κ y₀ = y₁ := by
      dsimp [κ]
      rw [hφy₀, (mChart k z).right_inv hy₁]
    obtain ⟨e, -, he2⟩ := hder y₀ hy₀N
    rw [hκy₀] at he2
    exact ⟨N, κ, X, y₀, e, hN, hy₀N, hκy₀, hκ, hκmaps,
      fun y hy => (hder y hy).imp fun e' h => h.1, heq, he2, hXinj y₀ hy₀, hXlag y₀ hy₀,
      hXS y₀ hy₀⟩
  have hinj : ∀ z : M, ∀ y ∈ (mChart k z).target,
      Function.Injective (fderiv ℝ (mChartRep k F z) y) := by
    intro z y₁ hy₁ a b hab
    obtain ⟨_, _, X, y₀, e, -, -, -, -, -, -, -, hfd, hXinj, -, -⟩ := key z y₁ hy₁
    have h : fderiv ℝ X y₀ (e.symm a) = fderiv ℝ X y₀ (e.symm b) := by
      rw [hfd]; simpa using hab
    exact e.symm.injective (hXinj h)
  refine ⟨⟨hsmooth, hinj, fun z y₁ hy₁ a b => ?_⟩, fun z y₁ hy₁ => ?_⟩
  · obtain ⟨_, _, X, y₀, e, -, -, -, -, -, -, -, hfd, -, hXlag, -⟩ := key z y₁ hy₁
    have h := hXlag (e.symm a) (e.symm b)
    rw [hfd] at h
    simpa using h
  · obtain ⟨N, κ, X, y₀, e, hN, hy₀, hκy₀, hκ, hκmaps, hκinv, heq, hfd, -, -, hXS⟩ :=
      key z y₁ hy₁
    have hev : X =ᶠ[𝓝 y₀] mChartRep k F z ∘ κ := by
      filter_upwards [hN.mem_nhds hy₀] with w hw using heq w hw
    have h1 := flowVel_comp' J (isOpen_extChartAt_target (I := 𝓘(ℝ, Ek k)) z) (hsmooth z) (hinj z)
      hN hκ hκinv hκmaps hy₀
    have hev_vel : flowVel J X y₀ = flowVel J (mChartRep k F z ∘ κ) y₀ := by
      have hDX : fderiv ℝ X =ᶠ[𝓝 y₀] fderiv ℝ (mChartRep k F z ∘ κ) := hev.fderiv
      have hDDX : fderiv ℝ (fderiv ℝ X) =ᶠ[𝓝 y₀] fderiv ℝ (fderiv ℝ (mChartRep k F z ∘ κ)) :=
        hDX.fderiv
      have hH : meanCurv X =ᶠ[𝓝 y₀] meanCurv (mChartRep k F z ∘ κ) := by
        filter_upwards [hDX, hDDX] with w hw1 hw2
        simp only [meanCurv, hw1, hw2]
      have hJH : (fun w => J (meanCurv X w)) =ᶠ[𝓝 y₀]
          (fun w => J (meanCurv (mChartRep k F z ∘ κ) w)) :=
        hH.fun_comp (⇑J)
      have hJHd : fderiv ℝ (fun w => J (meanCurv X w)) =ᶠ[𝓝 y₀]
          fderiv ℝ (fun w => J (meanCurv (mChartRep k F z ∘ κ) w)) := hJH.fderiv
      have hpot : flowPot J X =ᶠ[𝓝 y₀] flowPot J (mChartRep k F z ∘ κ) := by
        filter_upwards [hDX, hJHd] with w hw1 hw2
        simp only [flowPot, hw1, hw2]
      simp only [flowVel, hDX.self_of_nhds, hpot.fderiv_eq]
    rw [hev_vel, h1, hκy₀] at hXS
    rw [hXS, hfd, perpOf_comp_equiv (hinj z y₁ hy₁) e, heq y₀ hy₀, hκy₀]

/-- **Unbranched Covering / Local Diffeomorphism Pullback Theorem on Smooth Manifolds:**
If `π : M' → M` is a `C^∞` local diffeomorphism (i.e. `ContMDiff` with injective chartwise
differential everywhere) and `F : M → V` is a smooth Lagrangian self-shrinker immersion with
constant `c`, then `F ∘ π : M' → V` is a smooth Lagrangian self-shrinker immersion with the
exact same constant `c`. -/
theorem isLagImmersion_and_isShrinker_comp_localDiffeo
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (Ek k) M'] [IsManifold 𝓘(ℝ, Ek k) ∞ M']
    {J : V →L[ℝ] V} {F : M → V} {c : ℝ} (hF : IsLagImmersionManifold k J F)
    (hS : IsShrinkerManifold k J F c) {π : M' → M}
    (hπ : ContMDiff 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ π)
    (hπ_inj : ∀ p : M',
      let y := mChart k p p
      Function.Injective
        (fderiv ℝ (mChart k (π p) ∘ π ∘ (mChart k p).symm) y)) :
    IsLagImmersionManifold k J (F ∘ π) ∧ IsShrinkerManifold k J (F ∘ π) c := by
  have hFs : ContMDiff 𝓘(ℝ, Ek k) 𝓘(ℝ, V) ∞ F := by
    intro q
    have hq_src : q ∈ (mChart k q).source := mem_extChartAt_source q
    have hq_tgt : mChart k q q ∈ (mChart k q).target := (mChart k q).map_source hq_src
    have hrep : ContDiffAt ℝ ∞ (mChartRep k F q) (mChart k q q) :=
      (hF.smooth q).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℝ, Ek k)) q).mem_nhds hq_tgt)
    have hchart : ContMDiffAt 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (mChart k q) q :=
      contMDiffAt_extChartAt
    have hcomp : ContMDiffAt 𝓘(ℝ, Ek k) 𝓘(ℝ, V) ∞ (mChartRep k F q ∘ mChart k q) q :=
      hrep.contMDiffAt.comp q hchart
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Ek k)) q] with x hx
    simp only [mChartRep, Function.comp_apply, (mChart k q).left_inv hx]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z'
    exact ((hFs.comp hπ).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Ek k)) (n := ∞) z')).contDiffOn
  · intro z' y' hy'
    let p' := (mChart k z').symm y'
    have hp'_src : p' ∈ (mChart k z').source := (mChart k z').map_target hy'
    have hp'_eq : mChart k z' p' = y' := (mChart k z').right_inv hy'
    let τ : Ek k → Ek k := mChart k (π p') ∘ π ∘ (mChart k z').symm
    let N : Set (Ek k) := (mChart k z').target ∩
      (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π p')).source)
    have hN : IsOpen N := by
      have hcont : ContinuousOn (π ∘ (mChart k z').symm) (mChart k z').target :=
        hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm z')
      exact hcont.isOpen_inter_preimage (isOpen_extChartAt_target z')
        (isOpen_extChartAt_source (π p'))
    have hy'N : y' ∈ N := ⟨hy', mem_extChartAt_source (π p')⟩
    have hτ : ContDiffOn ℝ ∞ τ N := by
      have hm1 : MapsTo ((mChart k z').symm) N (chartAt (Ek k) z').source := by
        intro w hw; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact (mChart k z').map_target hw.1
      have hm2 : MapsTo (π ∘ (mChart k z').symm) N (chartAt (Ek k) (π p')).source := by
        intro w hw; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hw.2
      have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k z').symm) N :=
        hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm z').mono inter_subset_left)
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π p')).comp hc1 hm2).contDiffOn
    have hev : mChartRep k (F ∘ π) z' =ᶠ[𝓝 y'] mChartRep k F (π p') ∘ τ := by
      filter_upwards [hN.mem_nhds hy'N] with w hw
      simp only [mChartRep, τ, Function.comp_apply]
      rw [(mChart k (π p')).left_inv hw.2]
    have hτy' : τ y' ∈ (mChart k (π p')).target := (mChart k (π p')).map_source hy'N.2
    have hdF : DifferentiableAt ℝ (mChartRep k F (π p')) (τ y') :=
      ((hF.smooth (π p')).contDiffAt
        ((isOpen_extChartAt_target (π p')).mem_nhds hτy')).differentiableAt (by simp)
    have hdτ : DifferentiableAt ℝ τ y' :=
      (hτ.contDiffAt (hN.mem_nhds hy'N)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp y' hdF hdτ]
    -- Show `fderiv ℝ τ y'` is injective by comparing `mChart k z'` with `mChart k p'` at `p'`
    have hp'p' : p' ∈ (mChart k p').source := mem_extChartAt_source p'
    let σ : Ek k → Ek k := mChart k p' ∘ (mChart k z').symm
    let Mset : Set (Ek k) := mOverlap k z' p' ∩
      (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π p')).source)
    have hMset : IsOpen Mset := by
      have ho1 : IsOpen (mOverlap k z' p') :=
        (continuousOn_extChartAt_symm z').isOpen_inter_preimage
          (isOpen_extChartAt_target z') (isOpen_extChartAt_source p')
      have hcont : ContinuousOn (π ∘ (mChart k z').symm) (mOverlap k z' p') :=
        hπ.continuous.comp_continuousOn ((continuousOn_extChartAt_symm z').mono inter_subset_left)
      exact hcont.isOpen_inter_preimage ho1 (isOpen_extChartAt_source (π p'))
    have hy'M : y' ∈ Mset := ⟨⟨hy', hp'p'⟩, hy'N.2⟩
    let τ₀ : Ek k → Ek k := mChart k (π p') ∘ π ∘ (mChart k p').symm
    have hev_τ : τ =ᶠ[𝓝 y'] τ₀ ∘ σ := by
      filter_upwards [hMset.mem_nhds hy'M] with w hw
      simp only [τ, τ₀, σ, Function.comp_apply]
      rw [(mChart k p').left_inv hw.1.2]
    have hσ_smooth : ContDiffOn ℝ ∞ σ (mOverlap k z' p') := by
      have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Ek k)) (n := ∞) p' z'
      have e : ((extChartAt 𝓘(ℝ, Ek k) z').symm ≫ extChartAt 𝓘(ℝ, Ek k) p').source =
          mOverlap k z' p' := by simp [mOverlap, PartialEquiv.trans_source]
      rwa [e] at h
    have hσ_inv_smooth : ContDiffOn ℝ ∞ (mTransition k p' z') (mOverlap k p' z') := by
      have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Ek k)) (n := ∞) z' p'
      have e : ((extChartAt 𝓘(ℝ, Ek k) p').symm ≫ extChartAt 𝓘(ℝ, Ek k) z').source =
          mOverlap k p' z' := by simp [mOverlap, PartialEquiv.trans_source]
      rwa [e] at h
    have ho_zp : IsOpen (mOverlap k z' p') :=
      (continuousOn_extChartAt_symm z').isOpen_inter_preimage
        (isOpen_extChartAt_target z') (isOpen_extChartAt_source p')
    have ho_pz : IsOpen (mOverlap k p' z') :=
      (continuousOn_extChartAt_symm p').isOpen_inter_preimage
        (isOpen_extChartAt_target p') (isOpen_extChartAt_source z')
    have hσy'_mem : σ y' ∈ mOverlap k p' z' := by
      refine ⟨(mChart k p').map_source hp'p', ?_⟩
      change (mChart k p').symm ((mChart k p') p') ∈ (mChart k z').source
      rw [(mChart k p').left_inv hp'p']
      exact hp'_src
    have hdσ : DifferentiableAt ℝ σ y' :=
      (hσ_smooth.contDiffAt (ho_zp.mem_nhds ⟨hy', hp'p'⟩)).differentiableAt (by simp)
    have hdσ_inv : DifferentiableAt ℝ (mTransition k p' z') (σ y') :=
      (hσ_inv_smooth.contDiffAt (ho_pz.mem_nhds hσy'_mem)).differentiableAt (by simp)
    have hid_σ : (mTransition k p' z') ∘ σ =ᶠ[𝓝 y'] id := by
      filter_upwards [ho_zp.mem_nhds ⟨hy', hp'p'⟩] with w hw
      simp only [mTransition, σ, Function.comp_apply]
      rw [(mChart k p').left_inv hw.2, (mChart k z').right_inv hw.1]
      rfl
    have hinj_σ : Function.Injective (fderiv ℝ σ y') := by
      have hcomp_σ := fderiv_comp y' hdσ_inv hdσ
      rw [hid_σ.fderiv_eq, fderiv_id] at hcomp_σ
      intro a b hab
      have := congrArg (fderiv ℝ (mTransition k p' z') (σ y')) hab
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp_σ] at this
      simpa using this
    let N₀ : Set (Ek k) := (mChart k p').target ∩
      (mChart k p').symm ⁻¹' (π ⁻¹' (mChart k (π p')).source)
    have hN₀ : IsOpen N₀ := by
      have hcont : ContinuousOn (π ∘ (mChart k p').symm) (mChart k p').target :=
        hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm p')
      exact hcont.isOpen_inter_preimage (isOpen_extChartAt_target p')
        (isOpen_extChartAt_source (π p'))
    have hσy'_N₀ : σ y' ∈ N₀ := by
      refine ⟨hσy'_mem.1, ?_⟩
      change π ((mChart k p').symm ((mChart k p') p')) ∈ (mChart k (π p')).source
      rw [(mChart k p').left_inv hp'p']
      exact mem_extChartAt_source (I := 𝓘(ℝ, Ek k)) (π p')
    have hτ₀_smooth : ContDiffOn ℝ ∞ τ₀ N₀ := by
      have hm2 : MapsTo (π ∘ (mChart k p').symm) N₀ (chartAt (Ek k) (π p')).source := by
        intro w hw; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hw.2
      have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k p').symm) N₀ :=
        hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p').mono inter_subset_left)
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π p')).comp hc1 hm2).contDiffOn
    have hdτ₀ : DifferentiableAt ℝ τ₀ (σ y') :=
      (hτ₀_smooth.contDiffAt (hN₀.mem_nhds hσy'_N₀)).differentiableAt (by simp)
    have hσy'_eq : σ y' = mChart k p' p' := rfl
    have hinj_τ : Function.Injective (fderiv ℝ τ y') := by
      rw [hev_τ.fderiv_eq, fderiv_comp y' hdτ₀ hdσ, hσy'_eq]
      exact (hπ_inj p').comp hinj_σ
    exact (hF.inj (π p') (τ y') hτy').comp hinj_τ
  · intro z' y' hy' a b
    let p' := (mChart k z').symm y'
    let τ : Ek k → Ek k := mChart k (π p') ∘ π ∘ (mChart k z').symm
    let N : Set (Ek k) := (mChart k z').target ∩
      (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π p')).source)
    have hN : IsOpen N :=
      (hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm z')).isOpen_inter_preimage
        (isOpen_extChartAt_target z') (isOpen_extChartAt_source (π p'))
    have hy'N : y' ∈ N := ⟨hy', mem_extChartAt_source (π p')⟩
    have hτ : ContDiffOn ℝ ∞ τ N := by
      have hm2 : MapsTo (π ∘ (mChart k z').symm) N (chartAt (Ek k) (π p')).source := by
        intro w hw; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hw.2
      have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k z').symm) N :=
        hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm z').mono inter_subset_left)
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π p')).comp hc1 hm2).contDiffOn
    have hev : mChartRep k (F ∘ π) z' =ᶠ[𝓝 y'] mChartRep k F (π p') ∘ τ := by
      filter_upwards [hN.mem_nhds hy'N] with w hw
      simp only [mChartRep, τ, Function.comp_apply]
      rw [(mChart k (π p')).left_inv hw.2]
    have hτy' : τ y' ∈ (mChart k (π p')).target := (mChart k (π p')).map_source hy'N.2
    have hdF : DifferentiableAt ℝ (mChartRep k F (π p')) (τ y') :=
      ((hF.smooth (π p')).contDiffAt
        ((isOpen_extChartAt_target (π p')).mem_nhds hτy')).differentiableAt (by simp)
    have hdτ : DifferentiableAt ℝ τ y' :=
      (hτ.contDiffAt (hN.mem_nhds hy'N)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp y' hdF hdτ]
    exact hF.lag (π p') (τ y') hτy' (fderiv ℝ τ y' a) (fderiv ℝ τ y' b)
  · -- Shrinker velocity pullback via `isLagImmersion_and_isShrinker_of_param`!
    -- Even cleaner: apply `flowVel_comp'` directly on an open neighborhood in `N` where `Dτ` is injective!
    intro z' y' hy'
    let p' := (mChart k z').symm y'
    let τ : Ek k → Ek k := mChart k (π p') ∘ π ∘ (mChart k z').symm
    let N : Set (Ek k) := (mChart k z').target ∩
      (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π p')).source)
    have hN : IsOpen N :=
      (hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm z')).isOpen_inter_preimage
        (isOpen_extChartAt_target z') (isOpen_extChartAt_source (π p'))
    have hy'N : y' ∈ N := ⟨hy', mem_extChartAt_source (π p')⟩
    have hτ : ContDiffOn ℝ ∞ τ N := by
      have hm2 : MapsTo (π ∘ (mChart k z').symm) N (chartAt (Ek k) (π p')).source := by
        intro w hw; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hw.2
      have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k z').symm) N :=
        hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm z').mono inter_subset_left)
      exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π p')).comp hc1 hm2).contDiffOn
    have hmaps : MapsTo τ N (mChart k (π p')).target :=
      fun w hw => (mChart k (π p')).map_source hw.2
    have hev : mChartRep k (F ∘ π) z' =ᶠ[𝓝 y'] mChartRep k F (π p') ∘ τ := by
      filter_upwards [hN.mem_nhds hy'N] with w hw
      simp only [mChartRep, τ, Function.comp_apply]
      rw [(mChart k (π p')).left_inv hw.2]
    -- Show `fderiv ℝ τ w` is injective for EVERY `w ∈ N` using injectivity of `mChartRep (F ∘ π) z'`!
    -- Indeed, for `w ∈ N`, `fderiv (mChartRep (F ∘ π) z') w = (fderiv (mChartRep F (π p')) (τ w)) ∘ (fderiv τ w)`,
    -- and we ALREADY proved above that `fderiv (mChartRep (F ∘ π) z') w` is injective for all `w ∈ (mChart k z').target`!
    have hinj_Fπ : ∀ w ∈ (mChart k z').target,
        Function.Injective (fderiv ℝ (mChartRep k (F ∘ π) z') w) := by
      -- Re-use the immersion branch just proved above by factoring through `hπ_inj` at `(mChart k z').symm w`
      intro w hw
      let q' := (mChart k z').symm w
      let τq : Ek k → Ek k := mChart k (π q') ∘ π ∘ (mChart k z').symm
      let Nq : Set (Ek k) := (mChart k z').target ∩
        (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π q')).source)
      have hNq : IsOpen Nq :=
        (hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm z')).isOpen_inter_preimage
          (isOpen_extChartAt_target z') (isOpen_extChartAt_source (π q'))
      have hwNq : w ∈ Nq := ⟨hw, mem_extChartAt_source (π q')⟩
      have hτq : ContDiffOn ℝ ∞ τq Nq := by
        have hm2 : MapsTo (π ∘ (mChart k z').symm) Nq (chartAt (Ek k) (π q')).source := by
          intro u hu; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hu.2
        have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k z').symm) Nq :=
          hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm z').mono inter_subset_left)
        exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π q')).comp hc1 hm2).contDiffOn
      have hevq : mChartRep k (F ∘ π) z' =ᶠ[𝓝 w] mChartRep k F (π q') ∘ τq := by
        filter_upwards [hNq.mem_nhds hwNq] with u hu
        simp only [mChartRep, τq, Function.comp_apply]
        rw [(mChart k (π q')).left_inv hu.2]
      have hτqw : τq w ∈ (mChart k (π q')).target := (mChart k (π q')).map_source hwNq.2
      have hdFq : DifferentiableAt ℝ (mChartRep k F (π q')) (τq w) :=
        ((hF.smooth (π q')).contDiffAt
          ((isOpen_extChartAt_target (π q')).mem_nhds hτqw)).differentiableAt (by simp)
      have hdτq : DifferentiableAt ℝ τq w :=
        (hτq.contDiffAt (hNq.mem_nhds hwNq)).differentiableAt (by simp)
      rw [hevq.fderiv_eq, fderiv_comp w hdFq hdτq]
      have hq'q' : q' ∈ (mChart k q').source := mem_extChartAt_source q'
      let σq : Ek k → Ek k := mChart k q' ∘ (mChart k z').symm
      let Mq : Set (Ek k) := mOverlap k z' q' ∩
        (mChart k z').symm ⁻¹' (π ⁻¹' (mChart k (π q')).source)
      have hMq : IsOpen Mq := by
        have ho1 : IsOpen (mOverlap k z' q') :=
          (continuousOn_extChartAt_symm z').isOpen_inter_preimage
            (isOpen_extChartAt_target z') (isOpen_extChartAt_source q')
        exact (hπ.continuous.comp_continuousOn
          ((continuousOn_extChartAt_symm z').mono inter_subset_left)).isOpen_inter_preimage
          ho1 (isOpen_extChartAt_source (π q'))
      have hwMq : w ∈ Mq := ⟨⟨hw, hq'q'⟩, hwNq.2⟩
      let τq₀ : Ek k → Ek k := mChart k (π q') ∘ π ∘ (mChart k q').symm
      have hev_τq : τq =ᶠ[𝓝 w] τq₀ ∘ σq := by
        filter_upwards [hMq.mem_nhds hwMq] with u hu
        simp only [τq, τq₀, σq, Function.comp_apply]
        rw [(mChart k q').left_inv hu.1.2]
      have ho_zq : IsOpen (mOverlap k z' q') :=
        (continuousOn_extChartAt_symm z').isOpen_inter_preimage
          (isOpen_extChartAt_target z') (isOpen_extChartAt_source q')
      have ho_qz : IsOpen (mOverlap k q' z') :=
        (continuousOn_extChartAt_symm q').isOpen_inter_preimage
          (isOpen_extChartAt_target q') (isOpen_extChartAt_source z')
      have hσq_smooth : ContDiffOn ℝ ∞ σq (mOverlap k z' q') := by
        have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Ek k)) (n := ∞) q' z'
        have e : ((extChartAt 𝓘(ℝ, Ek k) z').symm ≫ extChartAt 𝓘(ℝ, Ek k) q').source =
            mOverlap k z' q' := by simp [mOverlap, PartialEquiv.trans_source]
        rwa [e] at h
      have hσq_inv_smooth : ContDiffOn ℝ ∞ (mTransition k q' z') (mOverlap k q' z') := by
        have h := contDiffOn_ext_coord_change (I := 𝓘(ℝ, Ek k)) (n := ∞) z' q'
        have e : ((extChartAt 𝓘(ℝ, Ek k) q').symm ≫ extChartAt 𝓘(ℝ, Ek k) z').source =
            mOverlap k q' z' := by simp [mOverlap, PartialEquiv.trans_source]
        rwa [e] at h
      have hσqw_mem : σq w ∈ mOverlap k q' z' := by
        refine ⟨(mChart k q').map_source hq'q', ?_⟩
        change (mChart k q').symm ((mChart k q') q') ∈ (mChart k z').source
        rw [(mChart k q').left_inv hq'q']
        exact (mChart k z').map_target hw
      have hdσq : DifferentiableAt ℝ σq w :=
        (hσq_smooth.contDiffAt (ho_zq.mem_nhds ⟨hw, hq'q'⟩)).differentiableAt (by simp)
      have hdσq_inv : DifferentiableAt ℝ (mTransition k q' z') (σq w) :=
        (hσq_inv_smooth.contDiffAt (ho_qz.mem_nhds hσqw_mem)).differentiableAt (by simp)
      have hid_σq : (mTransition k q' z') ∘ σq =ᶠ[𝓝 w] id := by
        filter_upwards [ho_zq.mem_nhds ⟨hw, hq'q'⟩] with u hu
        simp only [mTransition, σq, Function.comp_apply]
        rw [(mChart k q').left_inv hu.2, (mChart k z').right_inv hu.1]
        rfl
      have hinj_σq : Function.Injective (fderiv ℝ σq w) := by
        have hc := fderiv_comp w hdσq_inv hdσq
        rw [hid_σq.fderiv_eq, fderiv_id] at hc
        intro a b hab
        have := congrArg (fderiv ℝ (mTransition k q' z') (σq w)) hab
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc] at this
        simpa using this
      let Nq₀ : Set (Ek k) := (mChart k q').target ∩
        (mChart k q').symm ⁻¹' (π ⁻¹' (mChart k (π q')).source)
      have hNq₀ : IsOpen Nq₀ :=
        (hπ.continuous.comp_continuousOn (continuousOn_extChartAt_symm q')).isOpen_inter_preimage
          (isOpen_extChartAt_target q') (isOpen_extChartAt_source (π q'))
      have hσqw_Nq₀ : σq w ∈ Nq₀ := by
        refine ⟨hσqw_mem.1, ?_⟩
        change π ((mChart k q').symm ((mChart k q') q')) ∈ (mChart k (π q')).source
        rw [(mChart k q').left_inv hq'q']
        exact mem_extChartAt_source (I := 𝓘(ℝ, Ek k)) (π q')
      have hτq₀ : ContDiffOn ℝ ∞ τq₀ Nq₀ := by
        have hm2 : MapsTo (π ∘ (mChart k q').symm) Nq₀ (chartAt (Ek k) (π q')).source := by
          intro u hu; rw [← extChartAt_source (I := 𝓘(ℝ, Ek k))]; exact hu.2
        have hc1 : ContMDiffOn 𝓘(ℝ, Ek k) 𝓘(ℝ, Ek k) ∞ (π ∘ (mChart k q').symm) Nq₀ :=
          hπ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm q').mono inter_subset_left)
        exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Ek k)) (n := ∞) (x := π q')).comp hc1 hm2).contDiffOn
      have hdτq₀ : DifferentiableAt ℝ τq₀ (σq w) :=
        (hτq₀.contDiffAt (hNq₀.mem_nhds hσqw_Nq₀)).differentiableAt (by simp)
      have hinj_τq : Function.Injective (fderiv ℝ τq w) := by
        rw [hev_τq.fderiv_eq, fderiv_comp w hdτq₀ hdσq]
        exact (hπ_inj q').comp hinj_σq
      exact (hF.inj (π q') (τq w) hτqw).comp hinj_τq
    have hτinv : ∀ w ∈ N, ∃ e : Ek k ≃L[ℝ] Ek k, (e : Ek k →L[ℝ] Ek k) = fderiv ℝ τ w := by
      intro w hw
      have hev_w : mChartRep k (F ∘ π) z' =ᶠ[𝓝 w] mChartRep k F (π p') ∘ τ := by
        filter_upwards [hN.mem_nhds hw] with u hu
        simp only [mChartRep, τ, Function.comp_apply]
        rw [(mChart k (π p')).left_inv hu.2]
      have hdFw : DifferentiableAt ℝ (mChartRep k F (π p')) (τ w) :=
        ((hF.smooth (π p')).contDiffAt
          ((isOpen_extChartAt_target (π p')).mem_nhds (hmaps hw))).differentiableAt (by simp)
      have hdτw : DifferentiableAt ℝ τ w :=
        (hτ.contDiffAt (hN.mem_nhds hw)).differentiableAt (by simp)
      have hchain_w : fderiv ℝ (mChartRep k (F ∘ π) z') w =
          (fderiv ℝ (mChartRep k F (π p')) (τ w)).comp (fderiv ℝ τ w) := by
        rw [hev_w.fderiv_eq, fderiv_comp w hdFw hdτw]
      have hinj_τw : Function.Injective (fderiv ℝ τ w) := by
        intro a b hab
        apply hinj_Fπ w hw.1
        rw [hchain_w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
      exact exists_equiv_of_injective_endo hinj_τw
    have hev_vel : flowVel J (mChartRep k (F ∘ π) z') y' =
        flowVel J (mChartRep k F (π p') ∘ τ) y' := by
      have hDX : fderiv ℝ (mChartRep k (F ∘ π) z') =ᶠ[𝓝 y']
          fderiv ℝ (mChartRep k F (π p') ∘ τ) := hev.fderiv
      have hDDX : fderiv ℝ (fderiv ℝ (mChartRep k (F ∘ π) z')) =ᶠ[𝓝 y']
          fderiv ℝ (fderiv ℝ (mChartRep k F (π p') ∘ τ)) := hDX.fderiv
      have hH : meanCurv (mChartRep k (F ∘ π) z') =ᶠ[𝓝 y']
          meanCurv (mChartRep k F (π p') ∘ τ) := by
        filter_upwards [hDX, hDDX] with w hw1 hw2
        simp only [meanCurv, hw1, hw2]
      have hJHd : fderiv ℝ (fun w => J (meanCurv (mChartRep k (F ∘ π) z') w)) =ᶠ[𝓝 y']
          fderiv ℝ (fun w => J (meanCurv (mChartRep k F (π p') ∘ τ) w)) := (hH.fun_comp (⇑J)).fderiv
      have hpot : flowPot J (mChartRep k (F ∘ π) z') =ᶠ[𝓝 y']
          flowPot J (mChartRep k F (π p') ∘ τ) := by
        filter_upwards [hDX, hJHd] with w hw1 hw2
        simp only [flowPot, hw1, hw2]
      simp only [flowVel, hDX.self_of_nhds, hpot.fderiv_eq]
    obtain ⟨e, he⟩ := hτinv y' hy'N
    have hdFy' : DifferentiableAt ℝ (mChartRep k F (π p')) (τ y') :=
      ((hF.smooth (π p')).contDiffAt
        ((isOpen_extChartAt_target (π p')).mem_nhds (hmaps hy'N))).differentiableAt (by simp)
    have hdτy' : DifferentiableAt ℝ τ y' :=
      (hτ.contDiffAt (hN.mem_nhds hy'N)).differentiableAt (by simp)
    have hfd_y' : fderiv ℝ (mChartRep k (F ∘ π) z') y' =
        (fderiv ℝ (mChartRep k F (π p')) (τ y')).comp (e : Ek k →L[ℝ] Ek k) := by
      rw [hev.fderiv_eq, fderiv_comp y' hdFy' hdτy', he]
    rw [hev_vel, flowVel_comp' J (isOpen_extChartAt_target (π p')) (hF.smooth (π p'))
      (hF.inj (π p')) hN hτ hτinv hmaps hy'N, hS (π p') (τ y') (hmaps hy'N), hfd_y',
      perpOf_comp_equiv (hF.inj (π p') (τ y') (hmaps hy'N)) e, hev.self_of_nhds]
    rfl

end WithSmoothManifold

end ManifoldLevel

end HigherGenusShrinkers
