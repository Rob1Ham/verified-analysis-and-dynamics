/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Solid-Ellipsoid GL(ℝⁿ) Invariance vs. Surface-Ellipsoid Distortion & Oblate Amplification

This file formalizes the mathematical results comparing solid ellipsoids and surface ellipsoids
in high-dimensional maximal-operator theory:

1. **Solid-Ellipsoid `GL(ℝⁿ)` Exact Weak-`(1, 1)` Invariance:**
   For every invertible linear transformation `A: ℝⁿ ≃L[ℝ] ℝⁿ`, the centered solid-ellipsoid
   Hardy–Littlewood maximal operator conjugates via Lebesgue Jacobian rescaling
   `f_A(z) = |det A| f(A z)` to `hlMaximal n`, preserving the `L¹` norm, the superlevel
   distribution product `λ · Vol{M_{E_A} f > λ}`, the `weakL1` quasinorm, and every weak-`(1, 1)`
   operator constant `C` identically across all `n ≥ 1`.

2. **Surface-Ellipsoid Normal-Jacobian Weight Oscillation:**
   Under `u ↦ A u` from the unit sphere `S^{n-1}` onto `∂E_A = A(S^{n-1})`, the radial-shell
   normal step obeys `⟪A u, A⁻ᵀ u⟫ = ‖u‖² = 1`, giving normal thickness `1 / ‖A⁻ᵀ u‖` and
   anisotropic normal-Jacobian weight `w_A(u) ∝ ‖A⁻ᵀ u‖` whose exact oscillation ratio over
   `S^{n-1}` equals the condition number `‖A‖ · ‖A⁻¹‖` (and `b_max / b_min` along principal
   semi-axes `b: Fin n → ℝ`, attained at the principal-axis unit vectors).

3. **Oblate-Ellipsoid Two-Sheet Interior Trough `< 2` & Strict Amplification Over Round Spheres:**
   The two-sheet quadratic-cap profile `M_slab n` satisfies `M_slab n 0 = 2` (attained uniquely
   at `s = √(n + 2)` with negative midplane curvature `-4 / (n + 1) < 0`), dips strictly below `2`
   at an interior trough `x_* ∈ (0, 1)` for every `n ≥ 2`, yet satisfies the
   universal lower envelope `M_slab n x ≥ (√7 + 1) / 2` on `[0, 1)` and outer-flank decay
   `M_slab n x ≥ 1 / (|x| - 1)` on `|x| > 1`, yielding `W_n^* ≥ ((√7 + 3) / 4) (2 κ_n β_n)`
   (`(√7 + 3) / 4 > 1.4114`) for all `n ≥ 2` and `(148 / 100) (2 κ_n β_n) < W_n^*` across all
   `n ≥ 8` (`(14824 / 10000) (2 κ_n β_n) < W_n^*` for `n ≥ 9`), strictly exceeding the
   round-sphere collar benchmark `2 κ_n β_n`.

## Primary References
* E. M. Stein and J.-O. Strömberg, "Behavior of maximal functions in `ℝⁿ` for large `n`,"
  *Ark. Mat.* **21** (1983), no. 2, 259–269.
* J. Bourgain, "On high dimensional maximal functions associated to convex bodies,"
  *Amer. J. Math.* **108**(6) (1986), 1467–1476 (§1, p. 1468 & §5, pp. 1474–1475).
-/
import EuclideanMaximal.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace EuclideanMaximal

/-! ## 1. Solid-Ellipsoid `GL(ℝⁿ)` Exact Weak-`(1, 1)` Invariance -/

/-- Centered solid-ellipsoid Hardy–Littlewood maximal operator associated to
`A: EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`. -/
noncomputable def solidEllipsoidMaximal (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ r : ℝ, ⨆ _ : 0 < r,
    (volume ((fun w => x + A w) '' Metric.ball 0 r))⁻¹ *
      ∫⁻ y in (fun w => x + A w) '' Metric.ball 0 r, ‖f y‖ₑ

/-- `L¹`-normalized Jacobian rescaling `f_A(z) = |det A| · f(A z)` under `A ∈ GL(ℝⁿ)`. -/
noncomputable def jacobianRescale {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |LinearMap.det A.toLinearMap| * f (A z)

theorem det_continuousLinearEquiv_ne_zero {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det A.toLinearMap ≠ 0 :=
  (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

theorem abs_det_continuousLinearEquiv_pos {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    0 < |LinearMap.det A.toLinearMap| :=
  abs_pos.mpr (det_continuousLinearEquiv_ne_zero A)

/-- Change of variables for nonnegative Lebesgue integrals under `A ∈ GL(ℝⁿ)`:
`|det A| · ∫⁻ z, g(A z) = ∫⁻ x, g(x)`. -/
theorem abs_det_mul_lintegral_comp {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ENNReal) :
    ENNReal.ofReal |LinearMap.det A.toLinearMap| * (∫⁻ z, g (A z)) = ∫⁻ x, g x := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := det_continuousLinearEquiv_ne_zero A
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr hdet
  let e := A.toHomeomorph.toMeasurableEquiv
  have hmap : ∫⁻ x, g x ∂Measure.map A volume = ∫⁻ z, g (A z) :=
    lintegral_map_equiv g e
  have hmap_coe : Measure.map A (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      Measure.map A.toLinearMap volume := rfl
  rw [hmap_coe, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, lintegral_smul_measure,
    smul_eq_mul, abs_inv, ENNReal.ofReal_inv_of_pos hpos] at hmap
  have ha0 : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hatop : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← hmap, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]

/-- Exact `L¹` norm preservation under `f_A(z) = |det A| · f(A z)`. -/
theorem lintegral_enorm_jacobianRescale {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫⁻ z, ‖|LinearMap.det A.toLinearMap| * f (A z)‖ₑ) = ∫⁻ x, ‖f x‖ₑ := by
  have hpos : 0 ≤ |LinearMap.det A.toLinearMap| := abs_nonneg _
  have hmul : ∀ z, ‖|LinearMap.det A.toLinearMap| * f (A z)‖ₑ =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * ‖f (A z)‖ₑ := fun z => by
    rw [eNorm_mul, Real.eNorm_eq_ofReal hpos]
  simp_rw [hmul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact abs_det_mul_lintegral_comp A (fun x => ‖f x‖ₑ)

/-- Exact `Integrable` equivalence under `f_A(z) = |det A| · f(A z)`. -/
theorem integrable_iff_jacobianRescale {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Integrable f volume ↔
      Integrable (fun z => |LinearMap.det A.toLinearMap| * f (A z)) volume := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 := det_continuousLinearEquiv_ne_zero A
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr hdet
  let e := A.toHomeomorph.toMeasurableEquiv
  have hemb : MeasurableEmbedding A := e.measurableEmbedding
  have hmap_eq : Measure.map A (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc0 : ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))).ne'
  have hctop : ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    Integrable f volume
      ↔ Integrable f (ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| • volume) :=
        (integrable_smul_measure hc0 hctop).symm
    _ ↔ Integrable f (Measure.map A volume) := by rw [hmap_eq]
    _ ↔ Integrable (f ∘ A) volume := hemb.integrable_map_iff
    _ ↔ Integrable (fun z => |LinearMap.det A.toLinearMap| * f (A z)) volume :=
        (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') (f ∘ A)).symm

private lemma image_affine_ball_eq_image_ball {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (fun w => A z + A w) '' Metric.ball 0 r = A '' Metric.ball z r := by
  ext y
  simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨z + w, ?_, map_add A z w⟩
    simpa [add_sub_cancel_left] using hw
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u - z, hu, ?_⟩
    rw [← map_add A z (u - z), add_sub_cancel]

private lemma setLIntegral_image_continuousLinearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin n) → ENNReal) :
    ∫⁻ y in A '' s, g y =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * ∫⁻ w in s, g (A w) := by
  have hsA : MeasurableSet (A '' s) :=
    A.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
  rw [← lintegral_indicator hsA, ← abs_det_mul_lintegral_comp A, ← lintegral_indicator hs]
  congr 2
  ext w
  by_cases hw : w ∈ s
  · have hwA : A w ∈ A '' s := mem_image_of_mem A hw
    simp [hw, hwA]
  · have hwA : A w ∉ A '' s := by
      rintro ⟨u, hu, hAu⟩
      exact hw (A.injective hAu ▸ hu)
    simp [hw, hwA]

/-- Pointwise conjugation identity `M_{E_A^{solid}} f(A z) = M_{B_2^n}(f ∘ A)(z)`
(`Bourgain 1986, §1, p. 1468`). -/
theorem solidEllipsoidMaximal_apply_eq_hlMaximal_comp (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    solidEllipsoidMaximal n A f (A z) = hlMaximal n (f ∘ A) z := by
  unfold solidEllipsoidMaximal hlMaximal
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_det_continuousLinearEquiv_pos A
  have ha0 : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hatop : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ ⊤ := ENNReal.ofReal_ne_top
  congr 1; ext r; congr 1; ext _hr
  rw [image_affine_ball_eq_image_ball A z r,
    Measure.addHaar_image_continuousLinearEquiv volume A (Metric.ball z r),
    setLIntegral_image_continuousLinearEquiv A measurableSet_ball (fun y => ‖f y‖ₑ),
    ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop)]
  calc
    (ENNReal.ofReal |LinearMap.det A.toLinearMap|)⁻¹ * (volume (Metric.ball z r))⁻¹ *
        (ENNReal.ofReal |LinearMap.det A.toLinearMap| *
          ∫⁻ w in Metric.ball z r, ‖f (A w)‖ₑ)
      = ((ENNReal.ofReal |LinearMap.det A.toLinearMap|)⁻¹ *
          ENNReal.ofReal |LinearMap.det A.toLinearMap|) *
        ((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, ‖f (A w)‖ₑ) := by
          ac_rfl
    _ = (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, ‖(f ∘ A) w‖ₑ := by
          rw [ENNReal.inv_mul_cancel ha0 hatop, one_mul]; rfl

/-- Pointwise rescaled conjugation identity
`M_{E_A^{solid}} f(A z) = |det A|⁻¹ · M_{B_2^n} f_A(z)`. -/
theorem solidEllipsoidMaximal_apply_eq_inv_det_mul_hlMaximal (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    solidEllipsoidMaximal n A f (A z) =
      (ENNReal.ofReal |LinearMap.det A.toLinearMap|)⁻¹ *
        hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) z := by
  rw [solidEllipsoidMaximal_apply_eq_hlMaximal_comp]
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_det_continuousLinearEquiv_pos A
  have ha0 : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hatop : ENNReal.ofReal |LinearMap.det A.toLinearMap| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale : hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) z =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * hlMaximal n (f ∘ A) z := by
    unfold hlMaximal
    rw [ENNReal.mul_iSup]
    congr 1; ext r
    rw [ENNReal.mul_iSup]
    congr 1; ext _hr
    have hmul : ∀ y, ‖|LinearMap.det A.toLinearMap| * f (A y)‖ₑ =
        ENNReal.ofReal |LinearMap.det A.toLinearMap| * ‖(f ∘ A) y‖ₑ := fun y => by
      rw [eNorm_mul, Real.eNorm_eq_ofReal hpos.le]; rfl
    simp_rw [hmul]
    rw [lintegral_const_mul' _ _ hatop]
    ac_rfl
  rw [hscale, ← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]

/-- Exact superlevel distribution identity:
`λ · Vol{M_{E_A^{solid}} f > λ} = (|det A| λ) · Vol{M_{B_2^n} f_A > |det A| λ}`. -/
theorem solidEllipsoidMaximal_distribution_eq (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < solidEllipsoidMaximal n A f x} =
      ENNReal.ofReal (|LinearMap.det A.toLinearMap| * lam) *
        volume {z | ENNReal.ofReal (|LinearMap.det A.toLinearMap| * lam) <
          hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) z} := by
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_det_continuousLinearEquiv_pos A
  set a : ENNReal := ENNReal.ofReal |LinearMap.det A.toLinearMap|
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hset : {x | ENNReal.ofReal lam < solidEllipsoidMaximal n A f x} =
      A '' {z | ENNReal.ofReal (|LinearMap.det A.toLinearMap| * lam) <
        hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) z} := by
    ext x
    simp only [Set.mem_ofPred, mem_image]
    constructor
    · intro hx
      refine ⟨A.symm x, ?_, A.apply_symm_apply x⟩
      have hx' : ENNReal.ofReal lam < solidEllipsoidMaximal n A f (A (A.symm x)) := by
        simpa [A.apply_symm_apply x] using hx
      rw [solidEllipsoidMaximal_apply_eq_inv_det_mul_hlMaximal] at hx'
      rw [ENNReal.ofReal_mul' hlam.le]
      calc
        a * ENNReal.ofReal lam <
            a * (a⁻¹ * hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) (A.symm x)) :=
          ENNReal.mul_lt_mul_right ha0 hatop hx'
        _ = hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) (A.symm x) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
    · rintro ⟨z, hz, rfl⟩
      rw [solidEllipsoidMaximal_apply_eq_inv_det_mul_hlMaximal]
      rw [ENNReal.ofReal_mul' hlam.le] at hz
      have ha_inv0 : a⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hatop
      have ha_invtop : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha0
      calc
        ENNReal.ofReal lam = a⁻¹ * (a * ENNReal.ofReal lam) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
        _ < a⁻¹ * hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w)) z :=
          ENNReal.mul_lt_mul_right ha_inv0 ha_invtop hz
  rw [hset, Measure.addHaar_image_continuousLinearEquiv volume A, ENNReal.ofReal_mul' hlam.le]
  ac_rfl

/-- Exact `weakL1` quasinorm equality. -/
theorem weakL1_solidEllipsoidMaximal_eq (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weakL1 volume (solidEllipsoidMaximal n A f) =
      weakL1 volume (hlMaximal n (fun w => |LinearMap.det A.toLinearMap| * f (A w))) := by
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_det_continuousLinearEquiv_pos A
  unfold weakL1
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun lam hlam => ?_
    rw [solidEllipsoidMaximal_distribution_eq n A f hlam]
    exact le_iSup₂_of_le (|LinearMap.det A.toLinearMap| * lam) (mul_pos hpos hlam) le_rfl
  · refine iSup₂_le fun mu hmu => ?_
    have hlam : 0 < |LinearMap.det A.toLinearMap|⁻¹ * mu :=
      mul_pos (inv_pos.mpr hpos) hmu
    have hmul : |LinearMap.det A.toLinearMap| * (|LinearMap.det A.toLinearMap|⁻¹ * mu) = mu :=
      mul_inv_cancel_left₀ hpos.ne' mu
    refine le_iSup₂_of_le (|LinearMap.det A.toLinearMap|⁻¹ * mu) hlam ?_
    rw [solidEllipsoidMaximal_distribution_eq n A f hlam, hmul]

private lemma jacobianRescale_symm_cancel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun w => |LinearMap.det A.toLinearMap| *
      (|LinearMap.det A.symm.toLinearMap| * g (A.symm (A w)))) = g := by
  ext w
  have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_det_continuousLinearEquiv_pos A
  have hdet_symm : LinearMap.det A.symm.toLinearMap = (LinearMap.det A.toLinearMap)⁻¹ :=
    LinearEquiv.det_coe_symm A.toLinearEquiv
  rw [A.symm_apply_apply, hdet_symm, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Exact weak-`(1, 1)` operator-bound equivalence across all functions:
`c_n(E_A^{solid}) = c_n(B_2^n)` identically for every `A ∈ GL(ℝⁿ)` and every `n`. -/
theorem solidEllipsoidMaximal_hasWeakOneOneBound_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (C : ℝ) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        HasWeakOneOneBound volume (solidEllipsoidMaximal n A f) (∫⁻ x, ‖f x‖ₑ) C) ↔
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        HasWeakOneOneBound volume (hlMaximal n f) (∫⁻ x, ‖f x‖ₑ) C) := by
  simp_rw [← weakL1_le_iff_hasWeakOneOneBound]
  constructor
  · intro h g
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => |LinearMap.det A.symm.toLinearMap| * g (A.symm x)
    have hf := h f
    rw [weakL1_solidEllipsoidMaximal_eq n A f, jacobianRescale_symm_cancel A g,
      lintegral_enorm_jacobianRescale A.symm g] at hf
    exact hf
  · intro h f
    rw [weakL1_solidEllipsoidMaximal_eq n A f, ← lintegral_enorm_jacobianRescale A f]
    exact h (fun w => |LinearMap.det A.toLinearMap| * f (A w))

/-- Exact weak-`(1, 1)` operator-bound equivalence restricted to `Integrable` functions. -/
theorem solidEllipsoidMaximal_integrable_hasWeakOneOneBound_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (C : ℝ) :
    (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f volume →
        HasWeakOneOneBound volume (solidEllipsoidMaximal n A f) (∫⁻ x, ‖f x‖ₑ) C) ↔
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Integrable f volume →
        HasWeakOneOneBound volume (hlMaximal n f) (∫⁻ x, ‖f x‖ₑ) C) := by
  simp_rw [← weakL1_le_iff_hasWeakOneOneBound]
  constructor
  · intro h g hg
    let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => |LinearMap.det A.symm.toLinearMap| * g (A.symm x)
    have hf_int : Integrable f volume := (integrable_iff_jacobianRescale A.symm g).mp hg
    have hf := h f hf_int
    rw [weakL1_solidEllipsoidMaximal_eq n A f, jacobianRescale_symm_cancel A g,
      lintegral_enorm_jacobianRescale A.symm g] at hf
    exact hf
  · intro h f hf
    have hfA : Integrable (fun w => |LinearMap.det A.toLinearMap| * f (A w)) volume :=
      (integrable_iff_jacobianRescale A f).mp hf
    rw [weakL1_solidEllipsoidMaximal_eq n A f, ← lintegral_enorm_jacobianRescale A f]
    exact h _ hfA

/-! ## 2. Surface-Ellipsoid Normal-Jacobian Weight Oscillation -/

/-- Unnormalized surface normal-Jacobian weight `‖A⁻ᵀ u‖` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ellipsoidNormalWeight {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u‖

/-- Outward unit normal `ν_out(A u) = A⁻ᵀ u / ‖A⁻ᵀ u‖` to the surface ellipsoid `∂E_A = A(S^{n-1})`
at `A u` for `u ∈ S^{n-1}`. -/
noncomputable def ellipsoidOutwardNormal {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (ellipsoidNormalWeight A u)⁻¹ •
    ContinuousLinearMap.adjoint
      (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u

/-- Radial-shell normal-step inner-product identity `⟪A u, A⁻ᵀ u⟫ = ‖u‖²`. -/
theorem ellipsoidNormalStep_inner_eq_norm_sq {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪A u,
      ContinuousLinearMap.adjoint
        (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u⟫ =
      ‖u‖ ^ 2 := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪A.symm (A u), u⟫ = ‖u‖ ^ 2
  rw [A.symm_apply_apply, real_inner_self_eq_norm_sq]

private lemma mem_unit_sphere_iff {E : Type*} [SeminormedAddCommGroup E] {u : E} :
    u ∈ Metric.sphere (0 : E) 1 ↔ ‖u‖ = 1 := by
  simp

/-- On the unit sphere `S^{n-1}`, `⟪A u, A⁻ᵀ u⟫ = 1`. -/
theorem ellipsoidNormalStep_inner_eq_one {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪A u,
      ContinuousLinearMap.adjoint
        (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u⟫ = 1 := by
  have hunorm : ‖u‖ = 1 := mem_unit_sphere_iff.mp hu
  rw [ellipsoidNormalStep_inner_eq_norm_sq, hunorm, one_pow]

theorem ellipsoidNormalWeight_pos_of_mem_sphere {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ellipsoidNormalWeight A u := by
  refine norm_pos_iff.mpr fun hzero => ?_
  have h1 := ellipsoidNormalStep_inner_eq_one A hu
  rw [hzero, inner_zero_right] at h1
  exact zero_ne_one h1

/-- Unit-norm and normal-thickness identity `⟪A u, ν_out(A u)⟫ = 1 / ‖A⁻ᵀ u‖` on `S^{n-1}`. -/
theorem ellipsoidOutwardNormal_norm_and_step {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖ellipsoidOutwardNormal A u‖ = 1 ∧
      ⟪A u, ellipsoidOutwardNormal A u⟫ = 1 / ellipsoidNormalWeight A u := by
  have hw : 0 < ellipsoidNormalWeight A u := ellipsoidNormalWeight_pos_of_mem_sphere A hu
  unfold ellipsoidOutwardNormal
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw]
    exact inv_mul_cancel₀ hw.ne'
  · rw [inner_smul_right, ellipsoidNormalStep_inner_eq_one A hu, mul_one, one_div]

private lemma single_one_mem_unit_sphere {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  mem_unit_sphere_iff.mpr ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i)

private lemma unit_sphere_nonempty {n : ℕ} (hn : 0 < n) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, single_one_mem_unit_sphere ⟨0, hn⟩⟩⟩

/-- Exact supremum of `‖L u‖` on the unit sphere `S^{n-1}` equals the operator norm `‖L‖`. -/
theorem iSup_sphere_norm_clm {n : ℕ} (hn : 0 < n)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖L u‖) = ‖L‖ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := unit_sphere_nonempty hn
  have hbdd : BddAbove (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => ‖L u‖) := by
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
    simpa [hu] using L.le_opNorm (u : EuclideanSpace ℝ (Fin n))
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun u => ?_
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
    simpa [hu] using L.le_opNorm (u : EuclideanSpace ℝ (Fin n))
  · set M := ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖L u‖
    have hM0 : 0 ≤ M := by
      obtain ⟨u₀⟩ := ‹Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)›
      exact (norm_nonneg _).trans (le_ciSup hbdd u₀)
    refine L.opNorm_le_bound hM0 fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let ux : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, mem_unit_sphere_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn),
            inv_mul_cancel₀ hxn.ne'])⟩
      have hux : ‖L ux‖ ≤ M := le_ciSup hbdd ux
      have hx_eq : L x = ‖x‖ • L ux := by
        simp [ux, map_smul, smul_smul, mul_inv_cancel₀ hxn.ne']
      rw [hx_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hxn, mul_comm]
      exact mul_le_mul_of_nonneg_right hux hxn.le

/-- Exact supremum of `ellipsoidNormalWeight A` on `S^{n-1}` equals `‖A⁻¹‖`. -/
theorem iSup_sphere_ellipsoidNormalWeight {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) =
      ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
  unfold ellipsoidNormalWeight
  rw [iSup_sphere_norm_clm hn, LinearIsometryEquiv.norm_map]

/-- Exact infimum of `ellipsoidNormalWeight A` on `S^{n-1}` equals `‖A‖⁻¹`. -/
theorem iInf_sphere_ellipsoidNormalWeight {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) =
      ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := unit_sphere_nonempty hn
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  let C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hCB : ∀ x, C (B x) = x := fun x => by
    have hcomp : C ∘L B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      dsimp [B, C]
      rw [← ContinuousLinearMap.adjoint_comp]
      have hid : (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
          (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
        ContinuousLinearMap.ext fun y => A.symm_apply_apply y
      rw [hid, ContinuousLinearMap.adjoint_id]
    exact DFunLike.congr_fun hcomp x
  have hBC : ∀ y, B (C y) = y := fun y => by
    have hcomp : B ∘L C = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      dsimp [B, C]
      rw [← ContinuousLinearMap.adjoint_comp]
      have hid : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L
          (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
        ContinuousLinearMap.ext fun z => A.apply_symm_apply z
      rw [hid, ContinuousLinearMap.adjoint_id]
    exact DFunLike.congr_fun hcomp y
  have hCnorm_eq : ‖C‖ = ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
  have hCpos : 0 < ‖C‖ := by
    obtain ⟨u₀⟩ := ‹Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)›
    have hu₀ : ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u₀.2
    have h1 : (1 : ℝ) ≤ ‖C‖ * ‖B u₀‖ := by
      calc
        (1 : ℝ) = ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ := hu₀.symm
        _ = ‖C (B u₀)‖ := by rw [hCB]
        _ ≤ ‖C‖ * ‖B u₀‖ := C.le_opNorm (B u₀)
    exact pos_of_mul_pos_left (zero_lt_one.trans_le h1) (norm_nonneg _)
  have hbdd : BddBelow (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ellipsoidNormalWeight A u) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  rw [← hCnorm_eq]
  refine le_antisymm ?_ ?_
  · set m := ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u
    have hm_ge : ‖C‖⁻¹ ≤ m := by
      refine le_ciInf fun u => ?_
      have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
      have h1 : (1 : ℝ) ≤ ‖C‖ * ellipsoidNormalWeight A u := by
        calc
          (1 : ℝ) = ‖(u : EuclideanSpace ℝ (Fin n))‖ := hu.symm
          _ = ‖C (B u)‖ := by rw [hCB]
          _ ≤ ‖C‖ * ‖B u‖ := C.le_opNorm (B u)
      exact (inv_le_iff_one_le_mul₀' hCpos).mpr h1
    have hm_pos : 0 < m := (inv_pos.mpr hCpos).trans_le hm_ge
    have hC_le : ‖C‖ ≤ m⁻¹ := by
      refine C.opNorm_le_bound (inv_nonneg.mpr hm_pos.le) fun y => ?_
      by_cases hy : y = 0
      · simp [hy]
      · have hCy : C y ≠ 0 := fun h0 => hy (by rw [← hBC y, h0, map_zero])
        have hCyn : 0 < ‖C y‖ := norm_pos_iff.mpr hCy
        let uy : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨‖C y‖⁻¹ • C y, mem_unit_sphere_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCyn),
              inv_mul_cancel₀ hCyn.ne'])⟩
        have huy : m ≤ ellipsoidNormalWeight A uy := ciInf_le hbdd uy
        have hBuy : ellipsoidNormalWeight A uy = ‖C y‖⁻¹ * ‖y‖ := by
          change ‖B (‖C y‖⁻¹ • C y)‖ = _
          rw [map_smul, hBC, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCyn)]
        rw [hBuy] at huy
        have hmul : m * ‖C y‖ ≤ ‖y‖ := by
          calc
            m * ‖C y‖ ≤ (‖C y‖⁻¹ * ‖y‖) * ‖C y‖ :=
              mul_le_mul_of_nonneg_right huy hCyn.le
            _ = ‖y‖ := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hCyn.ne', one_mul]
        calc
          ‖C y‖ = m⁻¹ * (m * ‖C y‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
          _ ≤ m⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm_pos.le)
    have hprod_le : m * ‖C‖ ≤ 1 := by
      calc
        m * ‖C‖ ≤ m * m⁻¹ := mul_le_mul_of_nonneg_left hC_le hm_pos.le
        _ = 1 := mul_inv_cancel₀ hm_pos.ne'
    calc
      m = (m * ‖C‖) * ‖C‖⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hCpos.ne', mul_one]
      _ ≤ 1 * ‖C‖⁻¹ := mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hCpos.le)
      _ = ‖C‖⁻¹ := one_mul _
  · refine le_ciInf fun u => ?_
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
    have h1 : (1 : ℝ) ≤ ‖C‖ * ellipsoidNormalWeight A u := by
      calc
        (1 : ℝ) = ‖(u : EuclideanSpace ℝ (Fin n))‖ := hu.symm
        _ = ‖C (B u)‖ := by rw [hCB]
        _ ≤ ‖C‖ * ‖B u‖ := C.le_opNorm (B u)
    exact (inv_le_iff_one_le_mul₀' hCpos).mpr h1

/-- Exact oscillation ratio of `ellipsoidNormalWeight A` (and any positive scalar normalization
`w_A(u) = Z⁻¹ · ‖A⁻ᵀ u‖`, `Z > 0`) on `S^{n-1}` equals the condition number `‖A‖ · ‖A⁻¹‖`. -/
theorem oscillation_ratio_ellipsoidNormalWeight {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) /
      (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) =
      ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
  rw [iSup_sphere_ellipsoidNormalWeight hn A, iInf_sphere_ellipsoidNormalWeight hn A,
    div_inv_eq_mul, mul_comm]

theorem oscillation_ratio_normalized_ellipsoidNormalWeight {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {Z : ℝ} (hZ : 0 < Z) :
    (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u / Z) /
      (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u / Z) =
      ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := unit_sphere_nonempty hn
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hbdd_up : BddAbove (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ellipsoidNormalWeight A u) := by
    refine ⟨‖B‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
    simpa [ellipsoidNormalWeight, B, hu] using B.le_opNorm (u : EuclideanSpace ℝ (Fin n))
  have hbdd_upZ : BddAbove (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ellipsoidNormalWeight A u / Z) := by
    refine ⟨‖B‖ / Z, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_unit_sphere_iff.mp u.2
    have hle : ellipsoidNormalWeight A u ≤ ‖B‖ := by
      simpa [ellipsoidNormalWeight, B, hu] using B.le_opNorm (u : EuclideanSpace ℝ (Fin n))
    exact div_le_div_of_nonneg_right hle hZ.le
  have hbdd_dn : BddBelow (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ellipsoidNormalWeight A u) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  have hbdd_dnZ : BddBelow (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ellipsoidNormalWeight A u / Z) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact div_nonneg (norm_nonneg _) hZ.le⟩
  have hsupZ : (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ellipsoidNormalWeight A u / Z) =
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) / Z := by
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun u => div_le_div_of_nonneg_right (le_ciSup hbdd_up u) hZ.le
    · rw [div_le_iff₀ hZ]
      refine ciSup_le fun u => ?_
      have := mul_le_mul_of_nonneg_right (le_ciSup hbdd_upZ u) hZ.le
      rwa [div_mul_cancel₀ _ hZ.ne'] at this
  have hinfZ : (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ellipsoidNormalWeight A u / Z) =
      (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) / Z := by
    refine le_antisymm ?_ ?_
    · rw [le_div_iff₀ hZ]
      refine le_ciInf fun u => ?_
      have := mul_le_mul_of_nonneg_right (ciInf_le hbdd_dnZ u) hZ.le
      rwa [div_mul_cancel₀ _ hZ.ne'] at this
    · exact le_ciInf fun u => div_le_div_of_nonneg_right (ciInf_le hbdd_dn u) hZ.le
  rw [hsupZ, hinfZ, div_div_div_cancel_right₀ hZ.ne']
  exact oscillation_ratio_ellipsoidNormalWeight hn A

/-- Principal-axis diagonal linear equivalence `u ↦ (j ↦ b_j u_j)` on `EuclideanSpace ℝ (Fin n)`
for positive semi-axes `b: Fin n → ℝ`. -/
noncomputable def diagEllipsoidEquiv {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 < b j) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => WithLp.toLp 2 fun j => b j * u.ofLp j
      map_add' := fun u v => by ext j; simp [mul_add]
      map_smul' := fun c u => by ext j; simp [mul_left_comm]
      invFun := fun y => WithLp.toLp 2 fun j => (b j)⁻¹ * y.ofLp j
      left_inv := fun u => by
        ext j; simp [inv_mul_cancel_left₀ (hb j).ne']
      right_inv := fun y => by
        ext j; simp [mul_inv_cancel_left₀ (hb j).ne'] }

/-- Exact principal-axis oscillation theorem:
for semi-axes `b: Fin n → ℝ` (`b_j > 0`), the normal-Jacobian weight on `S^{n-1}` attains its
maximum `(inf_j b_j)⁻¹` at `e_{j_min}` and its minimum `(sup_j b_j)⁻¹` at `e_{j_max}`, with exact
oscillation ratio `b_max / b_min`. -/
theorem diagEllipsoid_normalWeight_oscillation_eq_ratio {n : ℕ} (hn : 0 < n)
    (b : Fin n → ℝ) (hb : ∀ j, 0 < b j) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let b_min := Finset.univ.inf' hne b
    let b_max := Finset.univ.sup' hne b
    (∃ j_min : Fin n, b j_min = b_min ∧
        ellipsoidNormalWeight (diagEllipsoidEquiv b hb) (EuclideanSpace.single j_min 1) =
          b_min⁻¹) ∧
      (∃ j_max : Fin n, b j_max = b_max ∧
        ellipsoidNormalWeight (diagEllipsoidEquiv b hb) (EuclideanSpace.single j_max 1) =
          b_max⁻¹) ∧
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ellipsoidNormalWeight (diagEllipsoidEquiv b hb) u) /
        (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ellipsoidNormalWeight (diagEllipsoidEquiv b hb) u) =
        b_max / b_min := by
  intro hne b_min b_max
  let A := diagEllipsoidEquiv b hb
  have hsymm_coord : ∀ (w : EuclideanSpace ℝ (Fin n)) (j : Fin n),
      (A.symm w).ofLp j = (b j)⁻¹ * w.ofLp j := fun _ _ => rfl
  have hadj_apply : ∀ u : EuclideanSpace ℝ (Fin n),
      ContinuousLinearMap.adjoint
        (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u = A.symm u := by
    intro u
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (A.symm v).ofLp j * u.ofLp j = v.ofLp j * (A.symm u).ofLp j
    rw [hsymm_coord, hsymm_coord]
    ring
  have hweight_sq : ∀ u : EuclideanSpace ℝ (Fin n),
      ellipsoidNormalWeight A u ^ 2 = ∑ j : Fin n, ((b j)⁻¹ * u.ofLp j) ^ 2 := by
    intro u
    unfold ellipsoidNormalWeight
    rw [hadj_apply, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  have hweight_single : ∀ j : Fin n,
      ellipsoidNormalWeight A (EuclideanSpace.single j 1) = (b j)⁻¹ := by
    intro j
    have hsq := hweight_sq (EuclideanSpace.single j 1)
    have hsum : (∑ k : Fin n, ((b k)⁻¹ * (EuclideanSpace.single j (1 : ℝ)).ofLp k) ^ 2) =
        ((b j)⁻¹) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hsum] at hsq
    have hnn1 : 0 ≤ ellipsoidNormalWeight A (EuclideanSpace.single j 1) := norm_nonneg _
    have hnn2 : 0 ≤ (b j)⁻¹ := inv_nonneg.mpr (hb j).le
    nlinarith [sq_nonneg (ellipsoidNormalWeight A (EuclideanSpace.single j 1) - (b j)⁻¹)]
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_mem_eq_inf' hne b
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' hne b
  have hb_min_eq : b_min = b j_min := hj_min
  have hb_max_eq : b_max = b j_max := hj_max
  have hb_min_pos : 0 < b_min := by rw [hb_min_eq]; exact hb j_min
  have hb_max_pos : 0 < b_max := by rw [hb_max_eq]; exact hb j_max
  refine ⟨⟨j_min, hb_min_eq.symm, by rw [hweight_single, hb_min_eq]⟩,
    ⟨j_max, hb_max_eq.symm, by rw [hweight_single, hb_max_eq]⟩, ?_⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := unit_sphere_nonempty hn
  have hsup : (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) =
      b_min⁻¹ := by
    have hub : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ellipsoidNormalWeight A u ≤ b_min⁻¹ := by
      intro u
      have hu1 : ∑ j : Fin n, (u.1.ofLp j) ^ 2 = 1 := by
        have hun : ‖u.1‖ = 1 := mem_unit_sphere_iff.mp u.2
        have hnsq := EuclideanSpace.norm_sq_eq u.1
        rw [hun, one_pow] at hnsq
        simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
      have hle_sq : ellipsoidNormalWeight A u.1 ^ 2 ≤ (b_min⁻¹) ^ 2 := by
        rw [hweight_sq]
        calc
          ∑ j : Fin n, ((b j)⁻¹ * u.1.ofLp j) ^ 2
            ≤ ∑ j : Fin n, (b_min⁻¹ * u.1.ofLp j) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hbj : b_min ≤ b j := Finset.inf'_le b (Finset.mem_univ j)
              have hinv : (b j)⁻¹ ≤ b_min⁻¹ := inv_anti₀ hb_min_pos hbj
              have hsqj : ((b j)⁻¹) ^ 2 ≤ (b_min⁻¹) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr (hb j).le) hinv 2
              simpa [mul_pow] using mul_le_mul_of_nonneg_right hsqj (sq_nonneg _)
          _ = (b_min⁻¹) ^ 2 * ∑ j : Fin n, (u.1.ofLp j) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ = (b_min⁻¹) ^ 2 := by rw [hu1, mul_one]
      have hnn1 : 0 ≤ ellipsoidNormalWeight A u.1 := norm_nonneg _
      have hnn2 : 0 ≤ b_min⁻¹ := inv_nonneg.mpr hb_min_pos.le
      nlinarith
    refine le_antisymm (ciSup_le hub) ?_
    let u_min : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single j_min 1, single_one_mem_unit_sphere j_min⟩
    have hbdd : BddAbove (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ellipsoidNormalWeight A u) := ⟨b_min⁻¹, by rintro _ ⟨u, rfl⟩; exact hub u⟩
    calc
      b_min⁻¹ = ellipsoidNormalWeight A u_min := by
        change b_min⁻¹ = ellipsoidNormalWeight A (EuclideanSpace.single j_min 1)
        rw [hweight_single, hb_min_eq]
      _ ≤ ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u :=
        le_ciSup hbdd u_min
  have hinf : (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u) =
      b_max⁻¹ := by
    have hlb : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b_max⁻¹ ≤ ellipsoidNormalWeight A u := by
      intro u
      have hu1 : ∑ j : Fin n, (u.1.ofLp j) ^ 2 = 1 := by
        have hun : ‖u.1‖ = 1 := mem_unit_sphere_iff.mp u.2
        have hnsq := EuclideanSpace.norm_sq_eq u.1
        rw [hun, one_pow] at hnsq
        simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
      have hge_sq : (b_max⁻¹) ^ 2 ≤ ellipsoidNormalWeight A u.1 ^ 2 := by
        rw [hweight_sq]
        calc
          (b_max⁻¹) ^ 2 = (b_max⁻¹) ^ 2 * ∑ j : Fin n, (u.1.ofLp j) ^ 2 := by rw [hu1, mul_one]
          _ = ∑ j : Fin n, (b_max⁻¹ * u.1.ofLp j) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ ≤ ∑ j : Fin n, ((b j)⁻¹ * u.1.ofLp j) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hbj : b j ≤ b_max := Finset.le_sup' b (Finset.mem_univ j)
              have hinv : b_max⁻¹ ≤ (b j)⁻¹ := inv_anti₀ (hb j) hbj
              have hsqj : (b_max⁻¹) ^ 2 ≤ ((b j)⁻¹) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hb_max_pos.le) hinv 2
              simpa [mul_pow] using mul_le_mul_of_nonneg_right hsqj (sq_nonneg _)
      have hnn1 : 0 ≤ ellipsoidNormalWeight A u.1 := norm_nonneg _
      have hnn2 : 0 ≤ b_max⁻¹ := inv_nonneg.mpr hb_max_pos.le
      nlinarith
    refine le_antisymm ?_ (le_ciInf hlb)
    let u_max : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single j_max 1, single_one_mem_unit_sphere j_max⟩
    have hbdd : BddBelow (range fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ellipsoidNormalWeight A u) := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    calc
      (⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ellipsoidNormalWeight A u)
        ≤ ellipsoidNormalWeight A u_max := ciInf_le hbdd u_max
      _ = b_max⁻¹ := by
        change ellipsoidNormalWeight A (EuclideanSpace.single j_max 1) = b_max⁻¹
        rw [hweight_single, hb_max_eq]
  rw [hsup, hinf, div_inv_eq_mul, inv_mul_eq_div]

/-! ## 3. Oblate-Ellipsoid Two-Sheet Interior Trough `< 2` & Strict Amplification -/

/-- Exact ball-to-quadratic-cap equivalence constant `κ_n = (1 + 2/n)^{n/2}`. -/
noncomputable def kappa_n (n : ℕ) : ℝ :=
  (1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2)

/-- High-`λ` hypersurface quadratic-cap collar factor
`β_n = (ω_{n-1} / ω_n) · (n + 1)^{(n-1)/2} / (n + 2)^{n/2}`. -/
noncomputable def beta_n (n : ℕ) : ℝ :=
  (omega_n (n - 1) / omega_n n) * ((n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) /
    ((n : ℝ) + 2) ^ ((n : ℝ) / 2)

theorem kappa_n_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kappa_n n := by
  unfold kappa_n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem beta_n_pos (n : ℕ) : 0 < beta_n n := by
  unfold beta_n
  have h1 : 0 < omega_n (n - 1) := omega_n_pos (n - 1)
  have h2 : 0 < omega_n n := omega_n_pos n
  positivity

/-- Two-sheet slab quadratic-cap kernel value at height `x ∈ ℝ` and scale `s > 0`. -/
noncomputable def slabSheetVal (n : ℕ) (x s : ℝ) : ℝ :=
  (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
    s ^ (-((n : ℝ) + 2)) *
    ((max (s ^ 2 - (1 - x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) +
      (max (s ^ 2 - (1 + x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2))

/-- Two-sheet slab quadratic-cap maximal profile `M_{slab, n}(x) = sup_{s > 0} slabSheetVal n x s`. -/
noncomputable def M_slab (n : ℕ) (x : ℝ) : ℝ :=
  ⨆ s ∈ Set.Ioi (0 : ℝ), slabSheetVal n x s

/-- Normalized two-sheet level-set functional
`W_n(τ) = (1/2) κ_n β_n τ · Vol_1 {x ∈ ℝ: M_slab n x > τ}`. -/
noncomputable def W_slab (n : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2) * kappa_n n * beta_n n * τ * (volume {x : ℝ | τ < M_slab n x}).toReal

/-! ### 3.1. Single-Sheet Exact Supremum `1 / d` and Boundedness of `slabSheetVal` -/

private noncomputable def singleSheetVal (n : ℕ) (d s : ℝ) : ℝ :=
  (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
    s ^ (-((n : ℝ) + 2)) * (max (s ^ 2 - d ^ 2) 0) ^ (((n : ℝ) + 1) / 2)

private lemma slabSheetVal_eq_add_singleSheetVal (n : ℕ) (x s : ℝ) :
    slabSheetVal n x s = singleSheetVal n |1 - x| s + singleSheetVal n |1 + x| s := by
  unfold slabSheetVal singleSheetVal
  rw [sq_abs, sq_abs, mul_add]

private lemma singleSheetVal_nonneg (n : ℕ) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    0 ≤ singleSheetVal n d s := by
  unfold singleSheetVal
  positivity

private lemma slabSheetVal_nonneg (n : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    0 ≤ slabSheetVal n x s := by
  rw [slabSheetVal_eq_add_singleSheetVal]
  exact add_nonneg (singleSheetVal_nonneg n _ hs) (singleSheetVal_nonneg n _ hs)

private lemma slabSheetVal_neg_x (n : ℕ) (x s : ℝ) :
    slabSheetVal n (-x) s = slabSheetVal n x s := by
  unfold slabSheetVal
  have h1 : (1 - -x) ^ 2 = (1 + x) ^ 2 := by ring
  have h2 : (1 + -x) ^ 2 = (1 - x) ^ 2 := by ring
  rw [h1, h2, add_comm ((max (s ^ 2 - (1 + x) ^ 2) 0) ^ _)]

theorem M_slab_neg (n : ℕ) (x : ℝ) : M_slab n (-x) = M_slab n x := by
  unfold M_slab
  simp_rw [slabSheetVal_neg_x]

/-- Polynomial-exponential inequality `(1 - t) t^{n+1} ≤ (n+1)^{n+1} / (n+2)^{n+2}` on `(0, 1)`,
with strict inequality whenever `t ≠ (n + 1) / (n + 2)`. -/
private lemma one_sub_mul_pow_le_peak (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * t ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2) ∧
      (t ≠ ((n : ℝ) + 1) / ((n : ℝ) + 2) →
        (1 - t) * t ^ (n + 1) < ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2)) := by
  set t0 : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have ht0_pos : 0 < t0 := div_pos hn1 hn2
  have h1_sub_t0 : 1 - t0 = 1 / ((n : ℝ) + 2) := by
    dsimp [t0]; field_simp; ring
  have h1_sub_t0_pos : 0 < 1 - t0 := by rw [h1_sub_t0]; positivity
  set δ : ℝ := t / t0 - 1
  have h1δ : 1 + δ = t / t0 := by dsimp [δ]; ring
  have h1δ_pos : 0 < 1 + δ := h1δ ▸ div_pos ht0 ht0_pos
  have hsub_rel : (1 - t) / (1 - t0) = 1 - ((n : ℝ) + 1) * δ := by
    rw [h1_sub_t0]
    have ht_eq : t = t0 * (1 + δ) := by rw [h1δ, mul_div_cancel₀ _ ht0_pos.ne']
    rw [ht_eq]
    dsimp [t0]
    field_simp
    ring
  have hsub_pos : 0 < 1 - ((n : ℝ) + 1) * δ := by
    rw [← hsub_rel]; exact div_pos (sub_pos.mpr ht1) h1_sub_t0_pos
  have hexp1 : (1 + δ) ^ (n + 1) ≤ rexp (((n : ℝ) + 1) * δ) := by
    have hexp_d : 1 + δ ≤ rexp δ := by linarith [add_one_le_exp δ]
    calc
      (1 + δ) ^ (n + 1) ≤ (rexp δ) ^ (n + 1) :=
        pow_le_pow_left₀ h1δ_pos.le hexp_d (n + 1)
      _ = rexp (((n : ℝ) + 1) * δ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp2 : 1 - ((n : ℝ) + 1) * δ ≤ rexp (-(((n : ℝ) + 1) * δ)) := by
    linarith [add_one_le_exp (-(((n : ℝ) + 1) * δ))]
  have hprod_le : ((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1) ≤ 1 := by
    rw [hsub_rel, ← h1δ]
    calc
      (1 - ((n : ℝ) + 1) * δ) * (1 + δ) ^ (n + 1)
        ≤ rexp (-(((n : ℝ) + 1) * δ)) * rexp (((n : ℝ) + 1) * δ) :=
          mul_le_mul hexp2 hexp1 (pow_nonneg h1δ_pos.le _) (exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpeak_eq : (1 - t0) * t0 ^ (n + 1) =
      ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2) := by
    rw [h1_sub_t0]
    dsimp [t0]
    rw [div_pow, one_div_mul_eq_div, div_div, ← pow_succ]
  have hpeak_pos : 0 < (1 - t0) * t0 ^ (n + 1) := by positivity
  have hlhs_eq : (1 - t) * t ^ (n + 1) =
      (((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1)) * ((1 - t0) * t0 ^ (n + 1)) := by
    have h1t0_ne : 1 - t0 ≠ 0 := h1_sub_t0_pos.ne'
    rw [div_pow]
    field_simp
  constructor
  · rw [hlhs_eq, ← hpeak_eq]
    exact mul_le_of_le_one_left hpeak_pos.le hprod_le
  · intro hne
    have hδ_ne : δ ≠ 0 := by
      intro hδ0
      apply hne
      have : t / t0 = 1 := by linarith [h1δ]
      exact (div_eq_one_iff_eq ht0_pos.ne').mp this
    have hexp1_lt : (1 + δ) ^ (n + 1) < rexp (((n : ℝ) + 1) * δ) := by
      have hexp_d_lt : 1 + δ < rexp δ := by linarith [add_one_lt_exp hδ_ne]
      calc
        (1 + δ) ^ (n + 1) < (rexp δ) ^ (n + 1) :=
          pow_lt_pow_left₀ hexp_d_lt h1δ_pos.le (Nat.succ_ne_zero n)
        _ = rexp (((n : ℝ) + 1) * δ) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hprod_lt : ((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1) < 1 := by
      rw [hsub_rel, ← h1δ]
      calc
        (1 - ((n : ℝ) + 1) * δ) * (1 + δ) ^ (n + 1)
          < rexp (-(((n : ℝ) + 1) * δ)) * rexp (((n : ℝ) + 1) * δ) :=
            mul_lt_mul_of_pos_of_nonneg hexp2 hexp1_lt hsub_pos (exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hlhs_eq, ← hpeak_eq]
    exact mul_lt_of_lt_one_left hpeak_pos hprod_lt

private lemma singleSheetVal_sq_eq (n : ℕ) {d s : ℝ} (hd : 0 < d) (hs : d < s) :
    singleSheetVal n d s ^ 2 =
      (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
        ((1 - (1 - d ^ 2 / s ^ 2)) * (1 - d ^ 2 / s ^ 2) ^ (n + 1)) := by
  have hs0 : 0 < s := hd.trans hs
  have hsd : 0 < s ^ 2 - d ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hs hd.le two_ne_zero)
  unfold singleSheetVal
  rw [max_eq_left hsd.le, mul_pow, mul_pow, div_pow]
  have hp1 : (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2)) ^ 2 = ((n : ℝ) + 2) ^ (n + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((n : ℝ) + 2) / 2 * (2 : ℕ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hp2 : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n : ℝ) + 1) ^ (n + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((n : ℝ) + 1) / 2 * (2 : ℕ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hp3 : (s ^ (-((n : ℝ) + 2))) ^ 2 = ((s ^ 2) ^ (n + 2))⁻¹ := by
    rw [← Real.rpow_natCast (s ^ _) 2, ← Real.rpow_mul hs0.le]
    have hmul : -((n : ℝ) + 2) * (2 : ℕ) = (2 : ℕ) * (-((n + 2 : ℕ) : ℝ)) := by push_cast; ring
    rw [hmul, Real.rpow_mul hs0.le, Real.rpow_natCast, Real.rpow_neg (sq_nonneg s),
      Real.rpow_natCast]
  have hp4 : ((s ^ 2 - d ^ 2) ^ (((n : ℝ) + 1) / 2)) ^ 2 = (s ^ 2 - d ^ 2) ^ (n + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsd.le]
    have hexp : ((n : ℝ) + 1) / 2 * (2 : ℕ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hp1, hp2, hp3, hp4]
  have hsub : s ^ 2 - d ^ 2 = s ^ 2 * (1 - d ^ 2 / s ^ 2) := by
    field_simp
  rw [hsub, mul_pow]
  have hs2ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
  have hpow : (s ^ 2) ^ (n + 2) = s ^ 2 * (s ^ 2) ^ (n + 1) := by rw [pow_succ']
  rw [hpow]
  field_simp
  ring

/-- Exact single-sheet maximization lemma: for `d > 0`, `singleSheetVal n d s ≤ 1 / d` across all
`s > 0`, attained uniquely at `s = √(n + 2) · d`. -/
private lemma singleSheetVal_le_and_peak (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (∀ {s : ℝ}, 0 < s → singleSheetVal n d s ≤ 1 / d) ∧
      singleSheetVal n d (Real.sqrt ((n : ℝ) + 2) * d) = 1 / d ∧
      (∀ {s : ℝ}, 0 < s → s ≠ Real.sqrt ((n : ℝ) + 2) * d → singleSheetVal n d s < 1 / d) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsqrt_gt : 1 < Real.sqrt ((n : ℝ) + 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs_peak_gt : d < Real.sqrt ((n : ℝ) + 2) * d := lt_mul_of_one_lt_left hd hsqrt_gt
  have hs_peak_pos : 0 < Real.sqrt ((n : ℝ) + 2) * d := hd.trans hs_peak_gt
  have h_le : ∀ {s : ℝ}, 0 < s → singleSheetVal n d s ≤ 1 / d := by
    intro s hs
    by_cases hsd : s ≤ d
    · have hle0 : s ^ 2 - d ^ 2 ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ hs.le hsd 2)
      unfold singleSheetVal
      rw [max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
      positivity
    · push Not at hsd
      set t : ℝ := 1 - d ^ 2 / s ^ 2
      have ht0 : 0 < t := by
        dsimp [t]
        rw [sub_pos, div_lt_one (pow_pos hs 2)]
        exact pow_lt_pow_left₀ hsd hd.le two_ne_zero
      have ht1 : t < 1 := by dsimp [t]; linarith [div_pos (pow_pos hd 2) (pow_pos hs 2)]
      have hpeak := (one_sub_mul_pow_le_peak n ht0 ht1).1
      have hsq := singleSheetVal_sq_eq n hd hsd
      have hsq_le : singleSheetVal n d s ^ 2 ≤ (1 / d) ^ 2 := by
        rw [hsq, one_div_pow]
        have hpos_pref : 0 < (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) :=
          by positivity
        calc
          (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
              ((1 - t) * t ^ (n + 1))
            ≤ (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
                (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left hpeak hpos_pref.le
          _ = 1 / d ^ 2 := by field_simp
      have hnn1 : 0 ≤ singleSheetVal n d s := singleSheetVal_nonneg n d hs
      have hnn2 : 0 ≤ 1 / d := by positivity
      nlinarith
  have h_eq : singleSheetVal n d (Real.sqrt ((n : ℝ) + 2) * d) = 1 / d := by
    have hsq := singleSheetVal_sq_eq n hd hs_peak_gt
    have ht_peak : 1 - d ^ 2 / (Real.sqrt ((n : ℝ) + 2) * d) ^ 2 =
        ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      rw [mul_pow, Real.sq_sqrt hn2.le]
      field_simp
      ring
    rw [ht_peak] at hsq
    have h1sub : 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by
      field_simp; ring
    rw [h1sub] at hsq
    have hsq1 : singleSheetVal n d (Real.sqrt ((n : ℝ) + 2) * d) ^ 2 = (1 / d) ^ 2 := by
      rw [hsq, div_pow, one_div_pow]
      have hpow : ((n : ℝ) + 2) ^ (n + 2) = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ (n + 1) := by
        rw [pow_succ']
      rw [hpow]
      field_simp
    have hnn1 : 0 ≤ singleSheetVal n d (Real.sqrt ((n : ℝ) + 2) * d) :=
      singleSheetVal_nonneg n d hs_peak_pos
    have hnn2 : 0 ≤ 1 / d := by positivity
    nlinarith [sq_nonneg (singleSheetVal n d (Real.sqrt ((n : ℝ) + 2) * d) - 1 / d)]
  refine ⟨h_le, h_eq, ?_⟩
  intro s hs hne
  by_cases hsd : s ≤ d
  · have hle0 : s ^ 2 - d ^ 2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hs.le hsd 2)
    unfold singleSheetVal
    rw [max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
    positivity
  · push Not at hsd
    set t : ℝ := 1 - d ^ 2 / s ^ 2
    have ht0 : 0 < t := by
      dsimp [t]; rw [sub_pos, div_lt_one (pow_pos hs 2)]
      exact pow_lt_pow_left₀ hsd hd.le two_ne_zero
    have ht1 : t < 1 := by dsimp [t]; linarith [div_pos (pow_pos hd 2) (pow_pos hs 2)]
    have ht_ne : t ≠ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      intro hteq
      apply hne
      have h1 : d ^ 2 / s ^ 2 = 1 / ((n : ℝ) + 2) := by
        have : 1 - t = 1 / ((n : ℝ) + 2) := by rw [hteq]; field_simp; ring
        dsimp [t] at this; linarith
      have hs2 : s ^ 2 = ((n : ℝ) + 2) * d ^ 2 := by
        field_simp at h1; linarith
      have hs2' : s ^ 2 = (Real.sqrt ((n : ℝ) + 2) * d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn2.le, hs2]
      nlinarith [hs, hs_peak_pos, sq_nonneg (s - Real.sqrt ((n : ℝ) + 2) * d)]
    have hlt := (one_sub_mul_pow_le_peak n ht0 ht1).2 ht_ne
    have hsq := singleSheetVal_sq_eq n hd hsd
    have hsq_lt : singleSheetVal n d s ^ 2 < (1 / d) ^ 2 := by
      rw [hsq, one_div_pow]
      have hpos_pref : 0 < (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) :=
        by positivity
      calc
        (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
            ((1 - t) * t ^ (n + 1))
          < (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
              (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2)) :=
            mul_lt_mul_of_pos_left hlt hpos_pref
        _ = 1 / d ^ 2 := by field_simp
    have hnn1 : 0 ≤ singleSheetVal n d s := singleSheetVal_nonneg n d hs
    have hnn2 : 0 ≤ 1 / d := by positivity
    nlinarith

/-- Pointwise subadditivity bound `slabSheetVal n x s ≤ |1 - x|⁻¹ + |1 + x|⁻¹` for `x ∉ {-1, 1}`. -/
theorem slabSheetVal_le_inv_add_inv (n : ℕ) {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1)
    {s : ℝ} (hs : 0 < s) :
    slabSheetVal n x s ≤ 1 / |1 - x| + 1 / |1 + x| := by
  have hd1 : 0 < |1 - x| := abs_pos.mpr (sub_ne_zero.mpr hx1.symm)
  have hd2 : 0 < |1 + x| := abs_pos.mpr (by intro h; apply hx2; linarith)
  rw [slabSheetVal_eq_add_singleSheetVal]
  exact add_le_add ((singleSheetVal_le_and_peak n hd1).1 hs)
    ((singleSheetVal_le_and_peak n hd2).1 hs)

private lemma M_slab_eq_ciSup_subtype (n : ℕ) {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    M_slab n x = ⨆ s : Set.Ioi (0 : ℝ), slabSheetVal n x s := by
  unfold M_slab
  have hbdd : BddAbove (range fun s : Set.Ioi (0 : ℝ) => slabSheetVal n x s) := by
    refine ⟨1 / |1 - x| + 1 / |1 + x|, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact slabSheetVal_le_inv_add_inv n hx1 hx2 s.2
  have hs0 : sSup (∅ : Set ℝ) ≤ ⨆ s : Set.Ioi (0 : ℝ), slabSheetVal n x s := by
    rw [Real.sSup_empty]
    exact (slabSheetVal_nonneg n x zero_lt_one).trans
      (le_ciSup hbdd ⟨1, mem_Ioi.mpr zero_lt_one⟩)
  exact cbiSup_eq_ciSup_subtype hbdd hs0

private lemma le_M_slab_of_pos (n : ℕ) {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1)
    {s : ℝ} (hs : 0 < s) :
    slabSheetVal n x s ≤ M_slab n x := by
  rw [M_slab_eq_ciSup_subtype n hx1 hx2]
  have hbdd : BddAbove (range fun u : Set.Ioi (0 : ℝ) => slabSheetVal n x u) := by
    refine ⟨1 / |1 - x| + 1 / |1 + x|, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact slabSheetVal_le_inv_add_inv n hx1 hx2 u.2
  exact le_ciSup hbdd ⟨s, hs⟩

private lemma M_slab_le_of_forall_le (n : ℕ) {x B : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1)
    (hB : ∀ s : ℝ, 0 < s → slabSheetVal n x s ≤ B) :
    M_slab n x ≤ B := by
  rw [M_slab_eq_ciSup_subtype n hx1 hx2]
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩⟩
  exact ciSup_le fun s => hB s.1 s.2

theorem M_slab_le_inv_add_inv (n : ℕ) {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    M_slab n x ≤ 1 / |1 - x| + 1 / |1 + x| :=
  M_slab_le_of_forall_le n hx1 hx2 (fun _ hs => slabSheetVal_le_inv_add_inv n hx1 hx2 hs)

/-! ### 3.2. Midplane Peak `M_slab n 0 = 2`, Curvature `-4 / (n + 1)`, Trough `< 2` -/

/-- Exact midplane value `M_slab n 0 = 2` -/
theorem M_slab_zero_eq_two (n : ℕ) : M_slab n 0 = 2 := by
  have hx1 : (0 : ℝ) ≠ 1 := zero_ne_one
  have hx2 : (0 : ℝ) ≠ -1 := by norm_num
  refine le_antisymm ?_ ?_
  · refine (M_slab_le_inv_add_inv n hx1 hx2).trans_eq ?_
    norm_num
  · have hs : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    have hval : slabSheetVal n 0 (Real.sqrt ((n : ℝ) + 2)) = 2 := by
      rw [slabSheetVal_eq_add_singleSheetVal]
      have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
      have h2 : |(1 : ℝ) + 0| = 1 := by norm_num
      rw [h1, h2]
      have hp := (singleSheetVal_le_and_peak n zero_lt_one).2.1
      rw [mul_one] at hp
      linarith
    exact hval ▸ le_M_slab_of_pos n hx1 hx2 hs

/-- Unique attainment of `slabSheetVal n 0 s = 2` at `s = √(n + 2)`. -/
theorem slabSheetVal_zero_lt_two_of_ne_sqrt (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hne : s ≠ Real.sqrt ((n : ℝ) + 2)) :
    slabSheetVal n 0 s < 2 := by
  rw [slabSheetVal_eq_add_singleSheetVal]
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  have h2 : |(1 : ℝ) + 0| = 1 := by norm_num
  rw [h1, h2]
  have hlt := (singleSheetVal_le_and_peak n zero_lt_one).2.2 hs (by simpa using hne)
  linarith

private lemma nonneg_of_hasDerivAt_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f a)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, 0 ≤ f' t) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => hf' y (interior_subset hy))
  exact hf0.trans (hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1)

/-- Quantitative sub-Gaussian refinement `1 + y ≤ exp(y - y² / 4)` for all `y ≤ 0`. -/
private lemma add_one_le_exp_sub_sq_div_four {y : ℝ} (hy : y ≤ 0) :
    1 + y ≤ rexp (y - y ^ 2 / 4) := by
  set b : ℝ := -y
  have hb : 0 ≤ b := neg_nonneg.mpr hy
  let φ : ℝ → ℝ := fun t => 1 - (1 - t) * rexp (t + t ^ 2 / 4)
  let φ' : ℝ → ℝ := fun t => ((t + t ^ 2) / 2) * rexp (t + t ^ 2 / 4)
  have hderiv : ∀ t ∈ Icc 0 b, HasDerivAt φ (φ' t) t := by
    intro t _ht
    have he : HasDerivAt (fun u => u + u ^ 2 / 4) (1 + t / 2) t :=
      ((hasDerivAt_id' t).fun_add (((hasDerivAt_id' t).fun_pow 2).div_const 4)).congr_deriv
        (by norm_num; ring)
    have hexp : HasDerivAt (fun u => rexp (u + u ^ 2 / 4))
        (rexp (t + t ^ 2 / 4) * (1 + t / 2)) t := he.exp
    have hlin : HasDerivAt (fun u => 1 - u) (-1) t := (hasDerivAt_id' t).const_sub 1
    exact ((hlin.fun_mul hexp).const_sub 1).congr_deriv (by dsimp [φ']; ring)
  have hφ0 : 0 ≤ φ 0 := by norm_num [φ]
  have hφ' : ∀ t ∈ Icc 0 b, 0 ≤ φ' t := by
    intro t ht
    dsimp [φ']
    have ht0 : 0 ≤ t := ht.1
    positivity
  have hpos := nonneg_of_hasDerivAt_nonneg hφ0 hderiv hφ' ⟨hb, le_rfl⟩
  dsimp [φ, b] at hpos
  have h1 : (1 + y) * rexp (-y + y ^ 2 / 4) ≤ 1 := by
    have : (1 - -y) * rexp (-y + (-y) ^ 2 / 4) ≤ 1 := by linarith
    simpa [sub_neg_eq_add] using this
  calc
    1 + y = ((1 + y) * rexp (-y + y ^ 2 / 4)) * rexp (y - y ^ 2 / 4) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -y + y ^ 2 / 4 + (y - y ^ 2 / 4) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    _ ≤ 1 * rexp (y - y ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = rexp (y - y ^ 2 / 4) := one_mul _

/-- Strict concavity comparison for the two-sheet sum across `s² ≥ n + 1`:
for `n ≥ 2`, `M ≥ n`, and `0 < x ≤ 1 / (3 n)`,
`(M + 2 x - x²)^{(n+1)/2} + (M - 2 x - x²)^{(n+1)/2} < 2 M^{(n+1)/2}`. -/
private lemma two_sheet_sum_lt_midplane_of_ge_n {n : ℕ} (hn : 2 ≤ n) {M x : ℝ}
    (hM : (n : ℝ) ≤ M) (hx0 : 0 < x) (hx1 : x ≤ 1 / (3 * (n : ℝ))) :
    (M + 2 * x - x ^ 2) ^ (((n : ℝ) + 1) / 2) +
      (M - 2 * x - x ^ 2) ^ (((n : ℝ) + 1) / 2) <
      2 * M ^ (((n : ℝ) + 1) / 2) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx_le_sixth : x ≤ 1 / 6 := by
    have : 6 ≤ 3 * (n : ℝ) := by linarith
    exact hx1.trans (one_div_le_one_div_of_le (by positivity) this)
  set p : ℝ := ((n : ℝ) + 1) / 2
  have hp_pos : 0 < p := by dsimp [p]; positivity
  let u1 : ℝ → ℝ := fun t => M + 2 * t - t ^ 2
  let u2 : ℝ → ℝ := fun t => M - 2 * t - t ^ 2
  have hu2_pos : ∀ t ∈ Icc 0 x, 0 < u2 t := by
    intro t ht
    have ht1 : t ≤ 1 / 6 := ht.2.trans hx_le_sixth
    dsimp [u2]
    nlinarith [ht.1]
  have hu1_pos : ∀ t ∈ Icc 0 x, 0 < u1 t := by
    intro t ht
    have h2 := hu2_pos t ht
    dsimp [u1, u2] at h2 ⊢
    linarith [ht.1]
  have hu1_deriv : ∀ t : ℝ, HasDerivAt u1 (2 - 2 * t) t := fun t =>
    ((((hasDerivAt_id' t).const_mul 2).const_add M).fun_sub ((hasDerivAt_id' t).fun_pow 2)).congr_deriv
      (by norm_num)
  have hu2_deriv : ∀ t : ℝ, HasDerivAt u2 (-2 - 2 * t) t := fun t =>
    ((((hasDerivAt_id' t).const_mul 2).const_sub M).fun_sub ((hasDerivAt_id' t).fun_pow 2)).congr_deriv
      (by norm_num)
  let f : ℝ → ℝ := fun t => u1 t ^ p + u2 t ^ p
  let f1 : ℝ → ℝ := fun t =>
    p * u1 t ^ (p - 1) * (2 - 2 * t) + p * u2 t ^ (p - 1) * (-2 - 2 * t)
  let f2 : ℝ → ℝ := fun t =>
    p * u1 t ^ (p - 2) * ((p - 1) * (2 - 2 * t) ^ 2 - 2 * u1 t) +
      p * u2 t ^ (p - 2) * ((p - 1) * (-2 - 2 * t) ^ 2 - 2 * u2 t)
  have hf_deriv : ∀ t ∈ Icc 0 x, HasDerivAt f (f1 t) t := by
    intro t ht
    have hr1 := (hu1_deriv t).rpow_const (p := p) (Or.inl (hu1_pos t ht).ne')
    have hr2 := (hu2_deriv t).rpow_const (p := p) (Or.inl (hu2_pos t ht).ne')
    exact (hr1.fun_add hr2).congr_deriv (by dsimp [f1]; ring)
  have hf1_deriv : ∀ t ∈ Icc 0 x, HasDerivAt f1 (f2 t) t := by
    intro t ht
    have hu1t : u1 t ≠ 0 := (hu1_pos t ht).ne'
    have hu2t : u2 t ≠ 0 := (hu2_pos t ht).ne'
    have hr1 := ((hu1_deriv t).rpow_const (p := p - 1) (Or.inl hu1t)).const_mul p
    have hr2 := ((hu2_deriv t).rpow_const (p := p - 1) (Or.inl hu2t)).const_mul p
    have hl1 : HasDerivAt (fun s => 2 - 2 * s) (-2) t :=
      (((hasDerivAt_id' t).const_mul 2).const_sub 2).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun s => -2 - 2 * s) (-2) t :=
      (((hasDerivAt_id' t).const_mul 2).const_sub (-2)).congr_deriv (by ring)
    refine ((hr1.fun_mul hl1).fun_add (hr2.fun_mul hl2)).congr_deriv ?_
    have hp1_sub : p - 1 - 1 = p - 2 := by ring
    have hpow1 : u1 t ^ (p - 1) = u1 t ^ (p - 2) * u1 t := by
      rw [← Real.rpow_add_one hu1t]; congr 1; ring
    have hpow2 : u2 t ^ (p - 1) = u2 t ^ (p - 2) * u2 t := by
      rw [← Real.rpow_add_one hu2t]; congr 1; ring
    dsimp [f2]
    rw [hp1_sub, hpow1, hpow2]
    ring
  have hf2_neg : ∀ t ∈ Icc 0 x, f2 t < 0 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htx : t ≤ 1 / (3 * (n : ℝ)) := ht.2.trans hx1
    have ht6 : t ≤ 1 / 6 := ht.2.trans hx_le_sixth
    have hnt : (n : ℝ) * t ≤ 1 / 3 := by
      have hn0 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
      have := (le_div_iff₀ hn0).mp htx
      linarith
    have hb1 : (p - 1) * (2 - 2 * t) ^ 2 - 2 * u1 t < 0 := by
      dsimp [p, u1]
      have hsq : (2 - 2 * t) ^ 2 ≤ 4 := by nlinarith
      have hu1_ge : M ≤ M + 2 * t - t ^ 2 := by nlinarith
      nlinarith
    have hb2 : (p - 1) * (-2 - 2 * t) ^ 2 - 2 * u2 t < 0 := by
      dsimp [p, u2]
      have h_alg : (((n : ℝ) - 1) / 2) * (-2 - 2 * t) ^ 2 - 2 * ((n : ℝ) - 2 * t - t ^ 2) =
          -2 + 4 * ((n : ℝ) * t) + 2 * ((n : ℝ) * t) * t := by ring
      have h_le : (((n : ℝ) + 1) / 2 - 1) * (-2 - 2 * t) ^ 2 - 2 * (M - 2 * t - t ^ 2) ≤
          (((n : ℝ) - 1) / 2) * (-2 - 2 * t) ^ 2 - 2 * ((n : ℝ) - 2 * t - t ^ 2) := by
        linarith
      rw [h_alg] at h_le
      nlinarith
    have hrp1 : 0 < p * u1 t ^ (p - 2) := mul_pos hp_pos (Real.rpow_pos_of_pos (hu1_pos t ht) _)
    have hrp2 : 0 < p * u2 t ^ (p - 2) := mul_pos hp_pos (Real.rpow_pos_of_pos (hu2_pos t ht) _)
    dsimp [f2]
    exact add_neg (mul_neg_of_pos_of_neg hrp1 hb1) (mul_neg_of_pos_of_neg hrp2 hb2)
  have hf1_anti : StrictAntiOn f1 (Icc 0 x) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 x)
      (fun y hy => (hf1_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf1_deriv y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => hf2_neg y (interior_subset hy))
  have hf1_zero : f1 0 = 0 := by
    have hu1_0 : u1 0 = M := by dsimp [u1]; ring
    have hu2_0 : u2 0 = M := by dsimp [u2]; ring
    dsimp [f1]
    rw [hu1_0, hu2_0]
    ring
  have hf1_neg_int : ∀ y ∈ interior (Icc 0 x), f1 y < 0 := by
    intro y hy
    rw [interior_Icc] at hy
    calc
      f1 y < f1 0 := hf1_anti ⟨le_rfl, hx0.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
      _ = 0 := hf1_zero
  have hf_anti : StrictAntiOn f (Icc 0 x) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 x)
      (fun y hy => (hf_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf_deriv y (interior_subset hy)).hasDerivWithinAt)
      hf1_neg_int
  have hlt := hf_anti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  dsimp [f, u1, u2] at hlt
  simpa [two_mul] using hlt

/-- Exact midplane second-derivative curvature identity at the optimal scale `s = √(n + 2)`:
`∂²_x|_{x = 0} slabSheetVal n x (√(n + 2)) = -4 / (n + 1) < 0` -/
theorem deriv_deriv_slabSheetVal_zero_sqrt {n : ℕ} (hn : 2 ≤ n) :
    deriv (deriv (fun x => slabSheetVal n x (Real.sqrt ((n : ℝ) + 2)))) 0 =
      -4 / ((n : ℝ) + 1) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set p : ℝ := ((n : ℝ) + 1) / 2
  set s0 : ℝ := Real.sqrt ((n : ℝ) + 2)
  have hs0_sq : s0 ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn2_pos.le
  have hpref : (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ p) *
      s0 ^ (-((n : ℝ) + 2)) = ((n : ℝ) + 1) ^ (-p) := by
    have hs0_pow : s0 ^ (-((n : ℝ) + 2)) = ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) := by
      dsimp [s0]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn2_pos.le]
      congr 1; ring
    rw [hs0_pow, Real.rpow_neg hn2_pos.le, Real.rpow_neg hn1_pos.le]
    field_simp
  let u1 : ℝ → ℝ := fun x => ((n : ℝ) + 1) + 2 * x - x ^ 2
  let u2 : ℝ → ℝ := fun x => ((n : ℝ) + 1) - 2 * x - x ^ 2
  have hu1_deriv : ∀ x : ℝ, HasDerivAt u1 (2 - 2 * x) x := fun x =>
    ((((hasDerivAt_id' x).const_mul 2).const_add ((n : ℝ) + 1)).fun_sub
      ((hasDerivAt_id' x).fun_pow 2)).congr_deriv (by norm_num)
  have hu2_deriv : ∀ x : ℝ, HasDerivAt u2 (-2 - 2 * x) x := fun x =>
    ((((hasDerivAt_id' x).const_mul 2).const_sub ((n : ℝ) + 1)).fun_sub
      ((hasDerivAt_id' x).fun_pow 2)).congr_deriv (by norm_num)
  let g : ℝ → ℝ := fun x => ((n : ℝ) + 1) ^ (-p) * (u1 x ^ p + u2 x ^ p)
  let g1 : ℝ → ℝ := fun x => ((n : ℝ) + 1) ^ (-p) *
    (p * u1 x ^ (p - 1) * (2 - 2 * x) + p * u2 x ^ (p - 1) * (-2 - 2 * x))
  have heq_nhds : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), slabSheetVal n x s0 = g x := by
    intro x hx
    unfold slabSheetVal
    change (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ p) * s0 ^ (-((n : ℝ) + 2)) *
        ((max (s0 ^ 2 - (1 - x) ^ 2) 0) ^ p + (max (s0 ^ 2 - (1 + x) ^ 2) 0) ^ p) = g x
    rw [hpref, hs0_sq]
    have h1 : (n : ℝ) + 2 - (1 - x) ^ 2 = u1 x := by dsimp [u1]; ring
    have h2 : (n : ℝ) + 2 - (1 + x) ^ 2 = u2 x := by dsimp [u2]; ring
    have hu1p : 0 < u1 x := by
      dsimp [u1]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [hx.1, hx.2]
    have hu2p : 0 < u2 x := by
      dsimp [u2]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [hx.1, hx.2]
    rw [h1, h2, max_eq_left hu1p.le, max_eq_left hu2p.le]
  have hg_deriv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (g1 x) x := by
    intro x hx
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hu1p : u1 x ≠ 0 := by dsimp [u1]; nlinarith [hx.1, hx.2]
    have hu2p : u2 x ≠ 0 := by dsimp [u2]; nlinarith [hx.1, hx.2]
    have hr1 := (hu1_deriv x).rpow_const (p := p) (Or.inl hu1p)
    have hr2 := (hu2_deriv x).rpow_const (p := p) (Or.inl hu2p)
    exact ((hr1.fun_add hr2).const_mul (((n : ℝ) + 1) ^ (-p))).congr_deriv (by dsimp [g1]; ring)
  have hderiv1_eq : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      deriv (fun y => slabSheetVal n y s0) x = g1 x := by
    intro x hx
    have hev : (fun y => slabSheetVal n y s0) =ᶠ[nhds x] g :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heq_nhds
    rw [hev.deriv_eq, (hg_deriv x hx).deriv]
  have hev1 : deriv (fun y => slabSheetVal n y s0) =ᶠ[nhds (0 : ℝ)] g1 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩) hderiv1_eq
  rw [hev1.deriv_eq]
  have hu1_0 : u1 0 = (n : ℝ) + 1 := by simp [u1]
  have hu2_0 : u2 0 = (n : ℝ) + 1 := by simp [u2]
  have hr1_0 := ((hu1_deriv 0).rpow_const (p := p - 1)
    (Or.inl (hu1_0.symm ▸ hn1_pos.ne'))).const_mul p
  have hr2_0 := ((hu2_deriv 0).rpow_const (p := p - 1)
    (Or.inl (hu2_0.symm ▸ hn1_pos.ne'))).const_mul p
  have hl1_0 : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-2) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 2).congr_deriv (by ring)
  have hl2_0 : HasDerivAt (fun x : ℝ => -2 - 2 * x) (-2) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub (-2)).congr_deriv (by ring)
  have hg1_0 : HasDerivAt g1 (-4 / ((n : ℝ) + 1)) 0 := by
    refine (((hr1_0.fun_mul hl1_0).fun_add (hr2_0.fun_mul hl2_0)).const_mul
      (((n : ℝ) + 1) ^ (-p))).congr_deriv ?_
    rw [hu1_0, hu2_0]
    have hp1 : ((n : ℝ) + 1) ^ (-p) * ((n : ℝ) + 1) ^ (p - 1 - 1) =
        (((n : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Real.rpow_add hn1_pos]
      have : -p + (p - 1 - 1) = -((2 : ℕ) : ℝ) := by ring
      rw [this, Real.rpow_neg hn1_pos.le, Real.rpow_natCast]
    have hp2 : ((n : ℝ) + 1) ^ (-p) * ((n : ℝ) + 1) ^ (p - 1) = ((n : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_add hn1_pos]
      have : -p + (p - 1) = -1 := by ring
      rw [this, Real.rpow_neg_one]
    calc
      ((n : ℝ) + 1) ^ (-p) *
          ((p * ((2 - 2 * 0) * (p - 1) * ((n : ℝ) + 1) ^ (p - 1 - 1)) * (2 - 2 * 0) +
              p * ((n : ℝ) + 1) ^ (p - 1) * -2) +
            (p * ((-2 - 2 * 0) * (p - 1) * ((n : ℝ) + 1) ^ (p - 1 - 1)) * (-2 - 2 * 0) +
              p * ((n : ℝ) + 1) ^ (p - 1) * -2))
        = (((n : ℝ) + 1) ^ (-p) * ((n : ℝ) + 1) ^ (p - 1 - 1)) * (8 * p * (p - 1)) -
            (((n : ℝ) + 1) ^ (-p) * ((n : ℝ) + 1) ^ (p - 1)) * (4 * p) := by ring
      _ = (((n : ℝ) + 1) ^ 2)⁻¹ * (8 * p * (p - 1)) - ((n : ℝ) + 1)⁻¹ * (4 * p) := by
          rw [hp1, hp2]
      _ = -4 / ((n : ℝ) + 1) := by
          dsimp [p]; field_simp; ring
  exact hg1_0.deriv

private lemma inv_one_sub_add_inv_one_add_four_le {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 864) :
    1 / (1 - z) + 1 / (1 + 4 * z) ≤ 2 - z := by
  have hden1 : 0 < 1 - z := by linarith
  have hden2 : 0 < 1 + 4 * z := by linarith
  rw [div_add_div _ _ hden1.ne' hden2.ne', div_le_iff₀ (mul_pos hden1 hden2)]
  have hid : (2 - z) * ((1 - z) * (1 + 4 * z)) - (1 * (1 + 4 * z) + (1 - z) * 1) =
      z * (2 - 11 * z + 4 * z ^ 2) := by ring
  have h2 : 0 ≤ 2 - 11 * z + 4 * z ^ 2 := by
    have : 0 ≤ 4 * z ^ 2 := by positivity
    linarith
  have hprod : 0 ≤ z * (2 - 11 * z + 4 * z ^ 2) := mul_nonneg hz0.le h2
  linarith

private lemma slabSheetVal_le_one_of_two_mul_pref_lt (n : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s)
    (hgt : 2 * (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) < s) :
    slabSheetVal n x s ≤ 1 := by
  have hp_nn : 0 ≤ ((n : ℝ) + 1) / 2 := by positivity
  have hm1 : max (s ^ 2 - (1 - x) ^ 2) 0 ≤ s ^ 2 :=
    max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg s)
  have hm2 : max (s ^ 2 - (1 + x) ^ 2) 0 ≤ s ^ 2 :=
    max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg s)
  have hr1 : (max (s ^ 2 - (1 - x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) ≤ s ^ ((n : ℝ) + 1) := by
    calc
      (max (s ^ 2 - (1 - x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2)
        ≤ (s ^ 2) ^ (((n : ℝ) + 1) / 2) := Real.rpow_le_rpow (le_max_right _ _) hm1 hp_nn
      _ = s ^ ((n : ℝ) + 1) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
          congr 1; push_cast; ring
  have hr2 : (max (s ^ 2 - (1 + x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) ≤ s ^ ((n : ℝ) + 1) := by
    calc
      (max (s ^ 2 - (1 + x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2)
        ≤ (s ^ 2) ^ (((n : ℝ) + 1) / 2) := Real.rpow_le_rpow (le_max_right _ _) hm2 hp_nn
      _ = s ^ ((n : ℝ) + 1) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
          congr 1; push_cast; ring
  unfold slabSheetVal
  have hpos_f : 0 ≤ (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) /
      ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) * s ^ (-((n : ℝ) + 2)) := by positivity
  have hmul_s : s ^ (-((n : ℝ) + 2)) * s ^ ((n : ℝ) + 1) = s⁻¹ := by
    rw [← Real.rpow_add hs]
    have : -((n : ℝ) + 2) + ((n : ℝ) + 1) = -1 := by ring
    rw [this, Real.rpow_neg_one]
  calc
    (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
        s ^ (-((n : ℝ) + 2)) *
        ((max (s ^ 2 - (1 - x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) +
          (max (s ^ 2 - (1 + x) ^ 2) 0) ^ (((n : ℝ) + 1) / 2))
      ≤ (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
          s ^ (-((n : ℝ) + 2)) * (s ^ ((n : ℝ) + 1) + s ^ ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hpos_f
    _ = 2 * (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) /
          ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) *
          (s ^ (-((n : ℝ) + 2)) * s ^ ((n : ℝ) + 1)) := by ring
    _ = (2 * (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) /
          ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2))) / s := by
          rw [hmul_s]; exact (div_eq_mul_inv _ s).symm
    _ ≤ 1 := (div_le_one hs).mpr hgt.le

/-- **Interior Trough Theorem:**
For every dimension `n ≥ 2`, there exists an interior point `x_* ∈ (0, 1)` where `M_slab n x_* < 2`
strictly. -/
theorem exists_interior_trough_M_slab_lt_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ x_star ∈ Set.Ioo (0 : ℝ) 1, M_slab n x_star < 2 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_ge : (3 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn1_cube : (27 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hn1_ge 3
    linarith
  set x_star : ℝ := 1 / (32 * ((n : ℝ) + 1) ^ 3)
  have hden_ge : (864 : ℝ) ≤ 32 * ((n : ℝ) + 1) ^ 3 := by linarith
  have hx_pos : 0 < x_star := by dsimp [x_star]; positivity
  have hx_le_864 : x_star ≤ 1 / 864 := by
    dsimp [x_star]
    exact one_div_le_one_div_of_le (by norm_num) hden_ge
  have hx_lt_one : x_star < 1 := by linarith
  have hx_le_third_n : x_star ≤ 1 / (3 * (n : ℝ)) := by
    dsimp [x_star]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq_ge : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
      calc
        (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2) := by
            refine le_mul_of_one_le_right hn1_pos.le ?_
            nlinarith
        _ = ((n : ℝ) + 1) ^ 3 := by ring
    linarith
  have hx_ne1 : x_star ≠ 1 := hx_lt_one.ne
  have hx_ne_neg1 : x_star ≠ -1 := by linarith
  set c_pref : ℝ := ((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)
  have hc_pref_pos : 0 < c_pref := by dsimp [c_pref]; positivity
  set B_far : ℝ := max (Real.sqrt ((n : ℝ) + 1)) (2 * c_pref + 2)
  have hsqrt_n1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hsqrt_le_B : Real.sqrt ((n : ℝ) + 1) ≤ B_far := le_max_left _ _
  -- Compactness on `[√(n+1), B_far]`:
  have hcont : ContinuousOn (slabSheetVal n x_star) (Icc (Real.sqrt ((n : ℝ) + 1)) B_far) := by
    unfold slabSheetVal
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl ?_
      linarith [hs.1]
    · have hp_nn : 0 ≤ ((n : ℝ) + 1) / 2 := by positivity
      have hc1 : Continuous fun s : ℝ =>
          (max (s ^ 2 - (1 - x_star) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) :=
        (Real.continuous_rpow_const hp_nn).comp
          (((continuous_pow 2).sub continuous_const).max continuous_const)
      have hc2 : Continuous fun s : ℝ =>
          (max (s ^ 2 - (1 + x_star) ^ 2) 0) ^ (((n : ℝ) + 1) / 2) :=
        (Real.continuous_rpow_const hp_nn).comp
          (((continuous_pow 2).sub continuous_const).max continuous_const)
      exact (hc1.add hc2).continuousOn
  obtain ⟨s_mid, hs_mid_mem, hs_mid_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hsqrt_le_B) hcont
  have hs_mid_lt_two : slabSheetVal n x_star s_mid < 2 := by
    have hs_sq_ge : (n : ℝ) + 1 ≤ s_mid ^ 2 := by
      have := pow_le_pow_left₀ hsqrt_n1_pos.le hs_mid_mem.1 2
      rwa [Real.sq_sqrt hn1_pos.le] at this
    set M : ℝ := s_mid ^ 2 - 1
    have hM_ge : (n : ℝ) ≤ M := by dsimp [M]; linarith
    have hs_mid_pos : 0 < s_mid := hsqrt_n1_pos.trans_le hs_mid_mem.1
    have hu1_eq : s_mid ^ 2 - (1 - x_star) ^ 2 = M + 2 * x_star - x_star ^ 2 := by
      dsimp [M]; ring
    have hu2_eq : s_mid ^ 2 - (1 + x_star) ^ 2 = M - 2 * x_star - x_star ^ 2 := by
      dsimp [M]; ring
    have hu1_pos : 0 < M + 2 * x_star - x_star ^ 2 := by nlinarith
    have hu2_pos : 0 < M - 2 * x_star - x_star ^ 2 := by nlinarith
    have hM_pos : 0 < M := by linarith
    have hlt_sum := two_sheet_sum_lt_midplane_of_ge_n hn hM_ge hx_pos hx_le_third_n
    have hval_x : slabSheetVal n x_star s_mid =
        c_pref * s_mid ^ (-((n : ℝ) + 2)) *
          ((M + 2 * x_star - x_star ^ 2) ^ (((n : ℝ) + 1) / 2) +
            (M - 2 * x_star - x_star ^ 2) ^ (((n : ℝ) + 1) / 2)) := by
      unfold slabSheetVal
      dsimp [c_pref]
      rw [hu1_eq, hu2_eq, max_eq_left hu1_pos.le, max_eq_left hu2_pos.le]
    have hval_0 : slabSheetVal n 0 s_mid =
        c_pref * s_mid ^ (-((n : ℝ) + 2)) * (2 * M ^ (((n : ℝ) + 1) / 2)) := by
      unfold slabSheetVal
      dsimp [c_pref]
      have h0 : s_mid ^ 2 - 1 ^ 2 = M := by dsimp [M]; ring
      rw [sub_zero, add_zero, h0, max_eq_left hM_pos.le, two_mul]
    have hpos_factor : 0 < c_pref * s_mid ^ (-((n : ℝ) + 2)) :=
      mul_pos hc_pref_pos (Real.rpow_pos_of_pos hs_mid_pos _)
    calc
      slabSheetVal n x_star s_mid < slabSheetVal n 0 s_mid := by
        rw [hval_x, hval_0]
        exact mul_lt_mul_of_pos_left hlt_sum hpos_factor
      _ ≤ 2 :=
        (slabSheetVal_le_inv_add_inv n zero_ne_one (by norm_num) hs_mid_pos).trans_eq (by norm_num)
  -- Uniform bound across all `s > 0`:
  set B_all : ℝ := max (max (1 / (1 - x_star)) (2 - x_star)) (max 1 (slabSheetVal n x_star s_mid))
  have hB_lt_two : B_all < 2 := by
    have h1 : 1 / (1 - x_star) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have h2 : 2 - x_star < 2 := by linarith
    exact max_lt (max_lt h1 h2) (max_lt one_lt_two hs_mid_lt_two)
  refine ⟨x_star, ⟨hx_pos, hx_lt_one⟩, (M_slab_le_of_forall_le n hx_ne1 hx_ne_neg1 ?_).trans_lt hB_lt_two⟩
  intro s hs
  by_cases hs1 : s ≤ 1 + x_star
  · -- Regime 1: `s ≤ 1 + x_star` (far sheet is zero)
    have hd1 : 0 < 1 - x_star := by linarith
    have habs1 : |1 - x_star| = 1 - x_star := abs_of_pos hd1
    have habs2 : |1 + x_star| = 1 + x_star := abs_of_pos (by linarith)
    have hfar0 : singleSheetVal n (1 + x_star) s = 0 := by
      unfold singleSheetVal
      have hle0 : s ^ 2 - (1 + x_star) ^ 2 ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ hs.le hs1 2)
      rw [max_eq_right hle0, Real.zero_rpow (by positivity), mul_zero]
    rw [slabSheetVal_eq_add_singleSheetVal, habs1, habs2, hfar0, add_zero]
    exact ((singleSheetVal_le_and_peak n hd1).1 hs).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hs1
    by_cases hs2 : s ≤ Real.sqrt ((n : ℝ) + 1)
    · -- Regime 2: `1 + x_star < s ≤ √(n + 1)`
      have hd1 : 0 < 1 - x_star := by linarith
      have hd2 : 0 < 1 + x_star := by linarith
      have habs1 : |1 - x_star| = 1 - x_star := abs_of_pos hd1
      have habs2 : |1 + x_star| = 1 + x_star := abs_of_pos hd2
      have hclose_le : singleSheetVal n (1 - x_star) s ≤ 1 / (1 - x_star) :=
        (singleSheetVal_le_and_peak n hd1).1 hs
      set d : ℝ := 1 + x_star
      set t : ℝ := 1 - d ^ 2 / s ^ 2
      set t0 : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have ht0_pos : 0 < t0 := div_pos hn1_pos hn2_pos
      have h1_sub_t0 : 1 - t0 = 1 / ((n : ℝ) + 2) := by dsimp [t0]; field_simp; ring
      have h1_sub_t0_pos : 0 < 1 - t0 := by rw [h1_sub_t0]; positivity
      have hs2_le : s ^ 2 ≤ (n : ℝ) + 1 := by
        have := pow_le_pow_left₀ hs.le hs2 2
        rwa [Real.sq_sqrt hn1_pos.le] at this
      have hd_gt_1 : 1 < d ^ 2 := by dsimp [d]; nlinarith
      have ht_pos : 0 < t := by
        dsimp [t]; rw [sub_pos, div_lt_one (pow_pos hs 2)]
        exact pow_lt_pow_left₀ hs1 hd2.le two_ne_zero
      have ht_lt_1 : t < 1 := by dsimp [t]; linarith [div_pos (pow_pos hd2 2) (pow_pos hs 2)]
      have ht_lt_n : t < (n : ℝ) / ((n : ℝ) + 1) := by
        dsimp [t]
        have hdiv : 1 / ((n : ℝ) + 1) < d ^ 2 / s ^ 2 := by
          calc
            1 / ((n : ℝ) + 1) ≤ 1 / s ^ 2 :=
              one_div_le_one_div_of_le (pow_pos hs 2) hs2_le
            _ < d ^ 2 / s ^ 2 := div_lt_div_of_pos_right hd_gt_1 (pow_pos hs 2)
        have h1 : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
        linarith
      set δ : ℝ := t / t0 - 1
      have h1δ : 1 + δ = t / t0 := by dsimp [δ]; ring
      have h1δ_pos : 0 < 1 + δ := h1δ ▸ div_pos ht_pos ht0_pos
      have hδ_lt : δ < -1 / ((n : ℝ) + 1) ^ 2 := by
        have hdiv_lt : t / t0 < ((n : ℝ) * ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ 2 := by
          have : t / t0 < ((n : ℝ) / ((n : ℝ) + 1)) / t0 :=
            div_lt_div_of_pos_right ht_lt_n ht0_pos
          refine this.trans_eq ?_
          dsimp [t0]; field_simp
        have hid : ((n : ℝ) * ((n : ℝ) + 2)) / ((n : ℝ) + 1) ^ 2 - 1 =
            -1 / ((n : ℝ) + 1) ^ 2 := by field_simp; ring
        dsimp [δ]; linarith
      have hδ_le0 : δ ≤ 0 := by
        have : -1 / ((n : ℝ) + 1) ^ 2 < 0 := by
          rw [neg_div, neg_lt_zero]; positivity
        linarith
      have hδ_sq : 1 / ((n : ℝ) + 1) ^ 4 < δ ^ 2 := by
        have hneg : 1 / ((n : ℝ) + 1) ^ 2 < -δ := by
          rw [neg_div] at hδ_lt; linarith
        have hpos_lhs : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        have hsq := pow_lt_pow_left₀ hneg hpos_lhs two_ne_zero
        calc
          1 / ((n : ℝ) + 1) ^ 4 = (1 / ((n : ℝ) + 1) ^ 2) ^ 2 := by field_simp
          _ < (-δ) ^ 2 := hsq
          _ = δ ^ 2 := neg_sq δ
      have hsub_rel : (1 - t) / (1 - t0) = 1 - ((n : ℝ) + 1) * δ := by
        rw [h1_sub_t0]
        have ht_eq : t = t0 * (1 + δ) := by rw [h1δ, mul_div_cancel₀ _ ht0_pos.ne']
        rw [ht_eq]; dsimp [t0]; field_simp; ring
      have hexp1 : (1 + δ) ^ (n + 1) ≤ rexp (((n : ℝ) + 1) * δ - ((n : ℝ) + 1) * δ ^ 2 / 4) := by
        calc
          (1 + δ) ^ (n + 1) ≤ (rexp (δ - δ ^ 2 / 4)) ^ (n + 1) :=
            pow_le_pow_left₀ h1δ_pos.le (add_one_le_exp_sub_sq_div_four hδ_le0) (n + 1)
          _ = rexp (((n : ℝ) + 1) * δ - ((n : ℝ) + 1) * δ ^ 2 / 4) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp2 : 1 - ((n : ℝ) + 1) * δ ≤ rexp (-(((n : ℝ) + 1) * δ)) := by
        linarith [add_one_le_exp (-(((n : ℝ) + 1) * δ))]
      have hprod_le : ((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1) ≤ rexp (-8 * x_star) := by
        rw [hsub_rel, ← h1δ]
        calc
          (1 - ((n : ℝ) + 1) * δ) * (1 + δ) ^ (n + 1)
            ≤ rexp (-(((n : ℝ) + 1) * δ)) *
                rexp (((n : ℝ) + 1) * δ - ((n : ℝ) + 1) * δ ^ 2 / 4) :=
              mul_le_mul hexp2 hexp1 (pow_nonneg h1δ_pos.le _) (exp_pos _).le
          _ = rexp (-(((n : ℝ) + 1) * δ ^ 2 / 4)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ rexp (-8 * x_star) := by
              refine Real.exp_le_exp.mpr ?_
              have hmul_sq : 1 / ((n : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) * δ ^ 2 := by
                have := mul_lt_mul_of_pos_left hδ_sq hn1_pos
                refine (le_of_eq ?_).trans_lt this
                field_simp
              have hx_rel : 8 * x_star = (1 / 4) * (1 / ((n : ℝ) + 1) ^ 3) := by
                dsimp [x_star]
                rw [mul_one_div (8 : ℝ), one_div_mul_one_div,
                  div_eq_div_iff (by positivity) (by positivity)]
                ring
              linarith
      have hfar_sq : singleSheetVal n d s ^ 2 ≤ (rexp (-4 * x_star)) ^ 2 := by
        rw [singleSheetVal_sq_eq n hd2 hs1]
        have hpeak_eq : (1 - t0) * t0 ^ (n + 1) =
            ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2) := by
          rw [h1_sub_t0]; dsimp [t0]; rw [div_pow, one_div_mul_eq_div, div_div, ← pow_succ]
        have hlhs_eq : (1 - t) * t ^ (n + 1) =
            (((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1)) *
              (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2)) := by
          have h1t0_ne : 1 - t0 ≠ 0 := h1_sub_t0_pos.ne'
          rw [← hpeak_eq, div_pow]; field_simp
        change (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
            ((1 - t) * t ^ (n + 1)) ≤ (rexp (-4 * x_star)) ^ 2
        rw [hlhs_eq]
        have hcancel : (1 / d ^ 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 1)) *
            ((((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1)) *
              (((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + 2) ^ (n + 2))) =
            (1 / d ^ 2) * (((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1)) := by
          field_simp
        rw [hcancel]
        have hd_inv_le : 1 / d ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hd2 2)]; linarith
        have h1_sub_t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_1
        have hprod_nn : 0 ≤ ((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1) := by positivity
        calc
          (1 / d ^ 2) * (((1 - t) / (1 - t0)) * (t / t0) ^ (n + 1))
            ≤ 1 * rexp (-8 * x_star) := mul_le_mul hd_inv_le hprod_le hprod_nn zero_le_one
          _ = (rexp (-4 * x_star)) ^ 2 := by
              rw [one_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hfar_le_exp : singleSheetVal n d s ≤ rexp (-4 * x_star) := by
        have hnn1 : 0 ≤ singleSheetVal n d s := singleSheetVal_nonneg n d hs
        have hnn2 : 0 ≤ rexp (-4 * x_star) := (exp_pos _).le
        nlinarith
      have hexp_le_inv : rexp (-4 * x_star) ≤ 1 / (1 + 4 * x_star) := by
        have h14 : 0 < 1 + 4 * x_star := by positivity
        rw [le_div_iff₀ h14]
        calc
          rexp (-4 * x_star) * (1 + 4 * x_star)
            ≤ rexp (-4 * x_star) * rexp (4 * x_star) :=
              mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (4 * x_star)]) (exp_pos _).le
          _ = 1 := by
              rw [← Real.exp_add]
              have : -4 * x_star + 4 * x_star = 0 := by ring
              rw [this, Real.exp_zero]
      have hsum_le : 1 / (1 - x_star) + 1 / (1 + 4 * x_star) ≤ 2 - x_star :=
        inv_one_sub_add_inv_one_add_four_le hx_pos hx_le_864
      rw [slabSheetVal_eq_add_singleSheetVal, habs1, habs2]
      exact ((add_le_add hclose_le (hfar_le_exp.trans hexp_le_inv)).trans hsum_le).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · push Not at hs2
      by_cases hs3 : s ≤ B_far
      · -- Regime 3: `√(n + 1) < s ≤ B_far` (compact interval maximum)
        exact (hs_mid_max ⟨hs2.le, hs3⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      · -- Regime 4: `s > B_far ≥ 2 * c_pref + 2`
        push Not at hs3
        have hs_gt_pref : 2 * c_pref < s := by
          have : 2 * c_pref + 2 ≤ B_far := le_max_right _ _
          linarith
        exact (slabSheetVal_le_one_of_two_mul_pref_lt n x_star hs hs_gt_pref).trans
          ((le_max_left _ _).trans (le_max_right _ _))

/-! ### 3.3. All-`n ≥ 2` Oblate-Slab Amplification Theorem -/

/-- Close-sheet lower bound `1 / (1 - x) ≤ M_slab n x` on `[0, 1)`. -/
theorem one_div_one_sub_le_M_slab (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    1 / (1 - x) ≤ M_slab n x := by
  have hd : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : x ≠ 1 := hx.2.ne
  have hx2 : x ≠ -1 := by linarith [hx.1]
  have hs : 0 < Real.sqrt ((n : ℝ) + 2) * (1 - x) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hd
  calc
    1 / (1 - x) = singleSheetVal n |1 - x| (Real.sqrt ((n : ℝ) + 2) * (1 - x)) := by
      rw [abs_of_pos hd]
      exact (singleSheetVal_le_and_peak n hd).2.1.symm
    _ ≤ slabSheetVal n x (Real.sqrt ((n : ℝ) + 2) * (1 - x)) := by
      rw [slabSheetVal_eq_add_singleSheetVal]
      exact le_add_of_nonneg_right (singleSheetVal_nonneg n _ hs)
    _ ≤ M_slab n x := le_M_slab_of_pos n hx1 hx2 hs

/-- Elementary Bernoulli inequality `1 + p * y ≤ (1 + y) ^ p` for `1 ≤ p` and `-1 < y`. -/
private lemma one_add_mul_le_rpow_of_ge_one {p y : ℝ} (hp : 1 ≤ p) (hy : -1 < y) :
    1 + p * y ≤ (1 + y) ^ p := by
  by_cases hy0 : 0 ≤ y
  · let g : ℝ → ℝ := fun t => (1 + t) ^ p - (1 + p * t)
    let g' : ℝ → ℝ := fun t => p * ((1 + t) ^ (p - 1) - 1)
    have hderiv : ∀ t ∈ Icc 0 y, HasDerivAt g (g' t) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p) (Or.inl h1t)
      have hd2 := ((hasDerivAt_id' t).const_mul p).const_add 1
      exact (hd1.fun_sub hd2).congr_deriv (by dsimp [g']; ring)
    have hg0 : 0 ≤ g 0 := by norm_num [g]
    have hg' : ∀ t ∈ Icc 0 y, 0 ≤ g' t := by
      intro t ht
      dsimp [g']
      have hge1 : (1 : ℝ) ≤ (1 + t) ^ (p - 1) :=
        Real.one_le_rpow (by linarith [ht.1]) (by linarith)
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hge1)
    have := nonneg_of_hasDerivAt_nonneg hg0 hderiv hg' ⟨hy0, le_rfl⟩
    dsimp [g] at this; linarith
  · push Not at hy0
    set b : ℝ := -y
    have hb0 : 0 < b := neg_pos.mpr hy0
    have hb1 : b < 1 := by dsimp [b]; linarith
    let g : ℝ → ℝ := fun t => (1 - t) ^ p - (1 - p * t)
    let g' : ℝ → ℝ := fun t => p * (1 - (1 - t) ^ (p - 1))
    have hderiv : ∀ t ∈ Icc 0 b, HasDerivAt g (g' t) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2, hb1]
      have hd1 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p) (Or.inl h1t)
      have hd2 := ((hasDerivAt_id' t).const_mul p).const_sub 1
      exact (hd1.fun_sub hd2).congr_deriv (by dsimp [g']; ring)
    have hg0 : 0 ≤ g 0 := by norm_num [g]
    have hg' : ∀ t ∈ Icc 0 b, 0 ≤ g' t := by
      intro t ht
      dsimp [g']
      have hle1 : (1 - t) ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [ht.2, hb1]) (by linarith [ht.1]) (by linarith)
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hle1)
    have := nonneg_of_hasDerivAt_nonneg hg0 hderiv hg' ⟨hb0.le, le_rfl⟩
    dsimp [g, b] at this
    have h1 : 1 - -y = 1 + y := by ring
    have h2 : 1 - p * -y = 1 + p * y := by ring
    rw [h1, h2] at this; linarith

/-- Symmetric convexity inequality `(1 + u)^p + (1 - u)^p ≥ 2` for `1 ≤ p` and `u ∈ [0, 1)`. -/
theorem rpow_add_sub_ge_two {p u : ℝ} (hp : 1 ≤ p) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    2 ≤ (1 + u) ^ p + (1 - u) ^ p := by
  have h1 := one_add_mul_le_rpow_of_ge_one hp (show -1 < u by linarith [hu.1])
  have h2 := one_add_mul_le_rpow_of_ge_one hp (show -1 < -u by linarith [hu.2])
  have hsub : 1 + -u = 1 - u := by ring
  rw [hsub] at h2
  linarith

/-- Symmetric two-sheet lower bound `2 / √(1 + x²) ≤ M_slab n x` on `[0, 1)`. -/
theorem two_div_sqrt_one_add_sq_le_M_slab {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    2 / Real.sqrt (1 + x ^ 2) ≤ M_slab n x := by
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  have hx1 : x ≠ 1 := hx.2.ne
  have hx2 : x ≠ -1 := by linarith [hx.1]
  set p : ℝ := ((n : ℝ) + 1) / 2
  have hp_ge1 : 1 ≤ p := by dsimp [p]; linarith
  set s : ℝ := Real.sqrt (((n : ℝ) + 2) * (1 + x ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hn2_pos h1x2)
  have hs_sq : s ^ 2 = ((n : ℝ) + 2) * (1 + x ^ 2) :=
    Real.sq_sqrt (mul_pos hn2_pos h1x2).le
  set v : ℝ := 2 * x / (((n : ℝ) + 1) * (1 + x ^ 2))
  have hv_mem : v ∈ Set.Ico (0 : ℝ) 1 := by
    have hx_nn : 0 ≤ x := hx.1
    refine ⟨by dsimp [v]; positivity, ?_⟩
    dsimp [v]
    rw [div_lt_one (mul_pos hn1_pos h1x2)]
    have : 2 * x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
    nlinarith
  have h1 : s ^ 2 - (1 - x) ^ 2 = (((n : ℝ) + 1) * (1 + x ^ 2)) * (1 + v) := by
    rw [hs_sq]; dsimp [v]; field_simp; ring
  have h2 : s ^ 2 - (1 + x) ^ 2 = (((n : ℝ) + 1) * (1 + x ^ 2)) * (1 - v) := by
    rw [hs_sq]; dsimp [v]; field_simp; ring
  have h1_pos : 0 < (((n : ℝ) + 1) * (1 + x ^ 2)) * (1 + v) := by
    have : 0 < 1 + v := by linarith [hv_mem.1]
    positivity
  have h2_pos : 0 < (((n : ℝ) + 1) * (1 + x ^ 2)) * (1 - v) := by
    have : 0 < 1 - v := by linarith [hv_mem.2]
    positivity
  have hval : slabSheetVal n x s =
      (1 / Real.sqrt (1 + x ^ 2)) * ((1 + v) ^ p + (1 - v) ^ p) := by
    unfold slabSheetVal
    change (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ p) * s ^ (-((n : ℝ) + 2)) *
        ((max (s ^ 2 - (1 - x) ^ 2) 0) ^ p + (max (s ^ 2 - (1 + x) ^ 2) 0) ^ p) = _
    rw [h1, h2, max_eq_left h1_pos.le, max_eq_left h2_pos.le,
      Real.mul_rpow (mul_pos hn1_pos h1x2).le (by linarith [hv_mem.1]),
      Real.mul_rpow (mul_pos hn1_pos h1x2).le (by linarith [hv_mem.2]),
      Real.mul_rpow hn1_pos.le h1x2.le]
    have hs_pow : s ^ (-((n : ℝ) + 2)) =
        ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 + x ^ 2) ^ (-(((n : ℝ) + 2) / 2)) := by
      dsimp [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hn2_pos h1x2).le,
        Real.mul_rpow hn2_pos.le h1x2.le]
      congr 2 <;> ring
    rw [hs_pow]
    have hx_pow : (1 + x ^ 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 + x ^ 2) ^ p =
        1 / Real.sqrt (1 + x ^ 2) := by
      rw [← Real.rpow_add h1x2]
      have hexp : -(((n : ℝ) + 2) / 2) + p = -(1 / 2 : ℝ) := by dsimp [p]; ring
      rw [hexp, Real.rpow_neg h1x2.le, ← Real.sqrt_eq_rpow, one_div]
    have hn2_cancel : ((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) *
        ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) = 1 := by
      rw [Real.rpow_neg hn2_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn2_pos _).ne']
    have hn1_ne : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn1_pos _).ne'
    calc
      (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / ((n : ℝ) + 1) ^ p) *
          (((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 + x ^ 2) ^ (-(((n : ℝ) + 2) / 2))) *
          (((n : ℝ) + 1) ^ p * (1 + x ^ 2) ^ p * (1 + v) ^ p +
            ((n : ℝ) + 1) ^ p * (1 + x ^ 2) ^ p * (1 - v) ^ p)
        = ((((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) * ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2))) *
            (((n : ℝ) + 1) ^ p / ((n : ℝ) + 1) ^ p)) *
            ((1 + x ^ 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 + x ^ 2) ^ p) *
            ((1 + v) ^ p + (1 - v) ^ p) := by ring
      _ = (1 / Real.sqrt (1 + x ^ 2)) * ((1 + v) ^ p + (1 - v) ^ p) := by
          rw [hn2_cancel, div_self hn1_ne, one_mul, one_mul, hx_pow]
  calc
    2 / Real.sqrt (1 + x ^ 2) = (1 / Real.sqrt (1 + x ^ 2)) * 2 := by ring
    _ ≤ (1 / Real.sqrt (1 + x ^ 2)) * ((1 + v) ^ p + (1 - v) ^ p) :=
      mul_le_mul_of_nonneg_left (rpow_add_sub_ge_two hp_ge1 hv_mem) (by positivity)
    _ = slabSheetVal n x s := hval.symm
    _ ≤ M_slab n x := le_M_slab_of_pos n hx1 hx2 hs_pos

/-- Exact crossover lower-envelope maximization on `[0, 1)`:
`max (1 / (1 - x)) (2 / √(1 + x²)) ≥ (√7 + 1) / 2` for every `x ∈ [0, 1)`, attained with exact
equality at `x = (4 - √7) / 3`. -/
theorem max_close_and_symmetric_ge_sqrt_seven {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Real.sqrt 7 + 1) / 2 ≤ max (1 / (1 - x)) (2 / Real.sqrt (1 + x ^ 2)) := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_gt2 : 2 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs7_lt3 : Real.sqrt 7 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hne : Real.sqrt 7 - 1 ≠ 0 := by linarith
  set xc : ℝ := (4 - Real.sqrt 7) / 3
  have h1_sub_xc : 1 - xc = (Real.sqrt 7 - 1) / 3 := by dsimp [xc]; ring
  have hclose_xc : 1 / (1 - xc) = (Real.sqrt 7 + 1) / 2 := by
    rw [h1_sub_xc]
    field_simp
    nlinarith [hsq7]
  have hsqrt_xc : Real.sqrt (1 + xc ^ 2) = 2 * (Real.sqrt 7 - 1) / 3 := by
    have hpos : 0 ≤ 2 * (Real.sqrt 7 - 1) / 3 := by linarith
    have hsq_eq : 1 + xc ^ 2 = (2 * (Real.sqrt 7 - 1) / 3) ^ 2 := by
      dsimp [xc]; nlinarith [hsq7]
    rw [hsq_eq, Real.sqrt_sq hpos]
  have hsym_xc : 2 / Real.sqrt (1 + xc ^ 2) = (Real.sqrt 7 + 1) / 2 := by
    rw [hsqrt_xc]
    field_simp
    nlinarith [hsq7]
  by_cases hge : xc ≤ x
  · refine le_trans ?_ (le_max_left _ _)
    rw [← hclose_xc]
    exact one_div_le_one_div_of_le (sub_pos.mpr hx.2) (by linarith)
  · push Not at hge
    refine le_trans ?_ (le_max_right _ _)
    rw [← hsym_xc]
    have h1x_le : 1 + x ^ 2 ≤ 1 + xc ^ 2 := by nlinarith [hx.1]
    have hsq_le : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + xc ^ 2) :=
      Real.sqrt_le_sqrt h1x_le
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq_le

theorem max_close_and_symmetric_eq_at_crossover :
    max (1 / (1 - (4 - Real.sqrt 7) / 3))
      (2 / Real.sqrt (1 + ((4 - Real.sqrt 7) / 3) ^ 2)) =
      (Real.sqrt 7 + 1) / 2 := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_gt1 : 1 < Real.sqrt 7 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hne : Real.sqrt 7 - 1 ≠ 0 := by linarith
  have h1 : 1 / (1 - (4 - Real.sqrt 7) / 3) = (Real.sqrt 7 + 1) / 2 := by
    have : 1 - (4 - Real.sqrt 7) / 3 = (Real.sqrt 7 - 1) / 3 := by ring
    rw [this]; field_simp; nlinarith [hsq7]
  have h2 : 2 / Real.sqrt (1 + ((4 - Real.sqrt 7) / 3) ^ 2) = (Real.sqrt 7 + 1) / 2 := by
    have hpos : 0 ≤ 2 * (Real.sqrt 7 - 1) / 3 := by linarith
    have hsq_eq : 1 + ((4 - Real.sqrt 7) / 3) ^ 2 = (2 * (Real.sqrt 7 - 1) / 3) ^ 2 := by
      nlinarith [hsq7]
    rw [hsq_eq, Real.sqrt_sq hpos]; field_simp; nlinarith [hsq7]
  rw [h1, h2, max_self]

/-- Universal all-`n ≥ 2` interior lower bound `(√7 + 1) / 2 ≤ M_slab n x` across `[0, 1)` -/
theorem sqrt_seven_add_one_div_two_le_M_slab {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Real.sqrt 7 + 1) / 2 ≤ M_slab n x := by
  have hn1 : 1 ≤ n := by omega
  calc
    (Real.sqrt 7 + 1) / 2 ≤ max (1 / (1 - x)) (2 / Real.sqrt (1 + x ^ 2)) :=
      max_close_and_symmetric_ge_sqrt_seven hx
    _ ≤ M_slab n x :=
      max_le (one_div_one_sub_le_M_slab n hx) (two_div_sqrt_one_add_sq_le_M_slab hn1 hx)

/-- Outer-flank lower bound `1 / (|x| - 1) ≤ M_slab n x` for `|x| > 1`, with strict inequality
whenever the close-sheet optimal scale `√(n + 2) (|x| - 1)` reaches the far sheet `|x| + 1`. -/
theorem one_div_abs_sub_one_le_M_slab (n : ℕ) {x : ℝ} (hx : 1 < |x|) :
    1 / (|x| - 1) ≤ M_slab n x := by
  have h_even : M_slab n |x| = M_slab n x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hx0, M_slab_neg]
  rw [← h_even]
  set y : ℝ := |x|
  have hy1 : 1 < y := hx
  have hd : 0 < y - 1 := sub_pos.mpr hy1
  have hy_ne1 : y ≠ 1 := hy1.ne'
  have hy_ne_neg1 : y ≠ -1 := by linarith
  have hs : 0 < Real.sqrt ((n : ℝ) + 2) * (y - 1) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hd
  have habs : |1 - y| = y - 1 := by rw [abs_sub_comm, abs_of_pos hd]
  calc
    1 / (y - 1) = singleSheetVal n |1 - y| (Real.sqrt ((n : ℝ) + 2) * (y - 1)) := by
      rw [habs]
      exact (singleSheetVal_le_and_peak n hd).2.1.symm
    _ ≤ slabSheetVal n y (Real.sqrt ((n : ℝ) + 2) * (y - 1)) := by
      rw [slabSheetVal_eq_add_singleSheetVal]
      exact le_add_of_nonneg_right (singleSheetVal_nonneg n _ hs)
    _ ≤ M_slab n y := le_M_slab_of_pos n hy_ne1 hy_ne_neg1 hs

theorem one_div_abs_sub_one_lt_M_slab_of_both_sheets (n : ℕ) {x : ℝ} (hx : 1 < |x|)
    (hboth : |x| + 1 < Real.sqrt ((n : ℝ) + 2) * (|x| - 1)) :
    1 / (|x| - 1) < M_slab n x := by
  have h_even : M_slab n |x| = M_slab n x := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_neg hx0, M_slab_neg]
  rw [← h_even]
  set y : ℝ := |x|
  have hy1 : 1 < y := hx
  have hd : 0 < y - 1 := sub_pos.mpr hy1
  have hy_ne1 : y ≠ 1 := hy1.ne'
  have hy_ne_neg1 : y ≠ -1 := by linarith
  set s0 : ℝ := Real.sqrt ((n : ℝ) + 2) * (y - 1)
  have hs0 : 0 < s0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) hd
  have habs1 : |1 - y| = y - 1 := by rw [abs_sub_comm, abs_of_pos hd]
  have habs2 : |1 + y| = 1 + y := abs_of_pos (by linarith [hy1])
  have hfar_pos : 0 < singleSheetVal n (1 + y) s0 := by
    unfold singleSheetVal
    have h1y : 1 + y < s0 := by linarith [hboth]
    have hdiff : 0 < s0 ^ 2 - (1 + y) ^ 2 :=
      sub_pos.mpr (pow_lt_pow_left₀ h1y (by linarith [hy1]) two_ne_zero)
    rw [max_eq_left hdiff.le]
    positivity
  calc
    1 / (y - 1) = singleSheetVal n |1 - y| s0 := by
      rw [habs1]; exact (singleSheetVal_le_and_peak n hd).2.1.symm
    _ < slabSheetVal n y s0 := by
      rw [slabSheetVal_eq_add_singleSheetVal, habs2]
      linarith
    _ ≤ M_slab n y := le_M_slab_of_pos n hy_ne1 hy_ne_neg1 hs0

/-- Global superlevel measure bound `Vol_1 {x: M_slab n x > τ} ≤ 8 / τ` for all `τ > 0`. -/
theorem volume_superlevel_M_slab_le (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    volume {x : ℝ | τ < M_slab n x} ≤ ENNReal.ofReal (8 / τ) := by
  have hsub : {x : ℝ | τ < M_slab n x} ⊆
      Ioo (-1 - 2 / τ) (-1 + 2 / τ) ∪ Ioo (1 - 2 / τ) (1 + 2 / τ) := by
    intro x hx
    simp only [Set.mem_ofPred] at hx
    by_contra hx_out
    simp only [mem_union, mem_Ioo, not_or, not_and] at hx_out
    have h1 : 2 / τ ≤ |1 + x| := by
      rcases le_or_gt 0 (1 + x) with h | h
      · rw [abs_of_nonneg h]
        by_cases hlt : -1 - 2 / τ < x
        · linarith [hx_out.1 hlt]
        · linarith [div_pos (by norm_num : (0 : ℝ) < 2) hτ]
      · rw [abs_of_neg h]
        have : x ≤ -1 - 2 / τ := by
          by_contra hgt
          push Not at hgt
          have := hx_out.1 hgt
          linarith [div_pos (by norm_num : (0 : ℝ) < 2) hτ]
        linarith
    have h2 : 2 / τ ≤ |1 - x| := by
      rcases le_or_gt 0 (1 - x) with h | h
      · rw [abs_of_nonneg h]
        have : x ≤ 1 - 2 / τ := by
          by_contra hgt
          push Not at hgt
          have := hx_out.2 hgt
          linarith [div_pos (by norm_num : (0 : ℝ) < 2) hτ]
        linarith
      · rw [abs_of_neg h]
        by_cases hlt : 1 - 2 / τ < x
        · linarith [hx_out.2 hlt]
        · linarith [div_pos (by norm_num : (0 : ℝ) < 2) hτ]
    have hd_pos : 0 < 2 / τ := div_pos (by norm_num) hτ
    have hx1 : x ≠ 1 := by
      intro heq; subst heq; simp at h2; linarith
    have hx2 : x ≠ -1 := by
      intro heq; subst heq; simp at h1; linarith
    have hle : M_slab n x ≤ τ := by
      calc
        M_slab n x ≤ 1 / |1 - x| + 1 / |1 + x| := M_slab_le_inv_add_inv n hx1 hx2
        _ ≤ 1 / (2 / τ) + 1 / (2 / τ) :=
          add_le_add (one_div_le_one_div_of_le hd_pos h2) (one_div_le_one_div_of_le hd_pos h1)
        _ = τ := by field_simp; ring
    linarith
  calc
    volume {x : ℝ | τ < M_slab n x}
      ≤ volume (Ioo (-1 - 2 / τ) (-1 + 2 / τ) ∪ Ioo (1 - 2 / τ) (1 + 2 / τ)) :=
        measure_mono hsub
    _ ≤ volume (Ioo (-1 - 2 / τ) (-1 + 2 / τ)) + volume (Ioo (1 - 2 / τ) (1 + 2 / τ)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (8 / τ) := by
        rw [Real.volume_Ioo, Real.volume_Ioo]
        have hlen1 : -1 + 2 / τ - (-1 - 2 / τ) = 4 / τ := by ring
        have hlen2 : 1 + 2 / τ - (1 - 2 / τ) = 4 / τ := by ring
        rw [hlen1, hlen2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Uniform dimension-free upper bound `W_slab n τ ≤ 4 κ_n β_n` for all `τ > 0`. -/
theorem W_slab_le_four_mul {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    W_slab n τ ≤ 4 * kappa_n n * beta_n n := by
  have hk : 0 < kappa_n n := kappa_n_pos hn
  have hb : 0 < beta_n n := beta_n_pos n
  have hvol := volume_superlevel_M_slab_le n hτ
  have htoReal : (volume {x : ℝ | τ < M_slab n x}).toReal ≤ 8 / τ := by
    calc
      (volume {x : ℝ | τ < M_slab n x}).toReal
        ≤ (ENNReal.ofReal (8 / τ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      _ = 8 / τ := ENNReal.toReal_ofReal (by positivity)
  unfold W_slab
  calc
    (1 / 2) * kappa_n n * beta_n n * τ * (volume {x : ℝ | τ < M_slab n x}).toReal
      ≤ (1 / 2) * kappa_n n * beta_n n * τ * (8 / τ) :=
        mul_le_mul_of_nonneg_left htoReal (by positivity)
    _ = 4 * kappa_n n * beta_n n := by field_simp; ring

/-- General lower-envelope-to-supremum bridge: if `L ≤ M_slab n x` across `x ∈ [0, 1)`, then
`((L + 1) / 2) * (2 κ_n β_n) ≤ ⨆ τ ∈ Ioi 0, W_slab n τ`. -/
private lemma sup_W_slab_ge_of_interior_lb {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L)
    (hlb : ∀ x ∈ Set.Ico (0 : ℝ) 1, L ≤ M_slab n x) :
    ((L + 1) / 2) * (2 * kappa_n n * beta_n n) ≤
      ⨆ τ ∈ Set.Ioi (0 : ℝ), (1 / 2) * kappa_n n * beta_n n * τ *
        (volume {x : ℝ | τ < M_slab n x}).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hk : 0 < kappa_n n := kappa_n_pos hn1
  have hb : 0 < beta_n n := beta_n_pos n
  change ((L + 1) / 2) * (2 * kappa_n n * beta_n n) ≤ ⨆ τ ∈ Set.Ioi (0 : ℝ), W_slab n τ
  have hbdd : BddAbove (range fun τ : Set.Ioi (0 : ℝ) => W_slab n τ) := by
    refine ⟨4 * kappa_n n * beta_n n, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact W_slab_le_four_mul hn1 τ.2
  have hs0 : sSup (∅ : Set ℝ) ≤ ⨆ τ : Set.Ioi (0 : ℝ), W_slab n τ := by
    rw [Real.sSup_empty]
    have hnn : 0 ≤ W_slab n 1 := by unfold W_slab; positivity
    exact hnn.trans (le_ciSup hbdd ⟨1, mem_Ioi.mpr zero_lt_one⟩)
  rw [cbiSup_eq_ciSup_subtype hbdd hs0]
  have h_tau_lb : ∀ τ ∈ Set.Ioo (0 : ℝ) L,
      kappa_n n * beta_n n * (τ + 1) ≤ ⨆ u : Set.Ioi (0 : ℝ), W_slab n u := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ.1
    have hτ_lt_L : τ < L := hτ.2
    have hinc : Ioo (-(1 + 1 / τ)) (1 + 1 / τ) \ ({-1, 1} : Set ℝ) ⊆
        {x : ℝ | τ < M_slab n x} := by
      intro x ⟨hx_ioo, hx_ne⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_ne
      simp only [Set.mem_ofPred]
      have habs_lt : |x| < 1 + 1 / τ := abs_lt.mpr hx_ioo
      rcases lt_trichotomy |x| 1 with hlt1 | heq1 | hgt1
      · have h_even : M_slab n |x| = M_slab n x := by
          rcases le_or_gt 0 x with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg h0, M_slab_neg]
        rw [← h_even]
        exact hτ_lt_L.trans_le (hlb |x| ⟨abs_nonneg x, hlt1⟩)
      · exfalso
        rcases eq_or_eq_neg_of_abs_eq heq1 with rfl | rfl
        · exact hx_ne.2 rfl
        · exact hx_ne.1 rfl
      · have hsub_lt : |x| - 1 < 1 / τ := by linarith
        have hdiv_gt : τ < 1 / (|x| - 1) := by
          rw [lt_div_iff₀ (sub_pos.mpr hgt1)]
          have := (lt_div_iff₀ hτ_pos).mp hsub_lt
          linarith
        exact hdiv_gt.trans_le (one_div_abs_sub_one_le_M_slab n hgt1)
    have hnull : volume ({-1, 1} : Set ℝ) = 0 :=
      measure_union_null (s := ({-1} : Set ℝ)) (t := ({1} : Set ℝ)) volume_singleton
        volume_singleton
    have hvol_ge : ENNReal.ofReal (2 * (1 + 1 / τ)) ≤ volume {x : ℝ | τ < M_slab n x} := by
      have hdiff : volume (Ioo (-(1 + 1 / τ)) (1 + 1 / τ) \ ({-1, 1} : Set ℝ)) =
          ENNReal.ofReal (2 * (1 + 1 / τ)) := by
        rw [measure_sdiff_null hnull, Real.volume_Ioo]
        congr 1; ring
      rw [← hdiff]
      exact measure_mono hinc
    have hfin : volume {x : ℝ | τ < M_slab n x} ≠ ⊤ :=
      ((volume_superlevel_M_slab_le n hτ_pos).trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal_ge : 2 * (1 + 1 / τ) ≤ (volume {x : ℝ | τ < M_slab n x}).toReal := by
      have := ENNReal.toReal_mono hfin hvol_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hW_ge : kappa_n n * beta_n n * (τ + 1) ≤ W_slab n τ := by
      unfold W_slab
      calc
        kappa_n n * beta_n n * (τ + 1)
          = (1 / 2) * kappa_n n * beta_n n * τ * (2 * (1 + 1 / τ)) := by field_simp
        _ ≤ (1 / 2) * kappa_n n * beta_n n * τ * (volume {x : ℝ | τ < M_slab n x}).toReal :=
          mul_le_mul_of_nonneg_left htoReal_ge (by positivity)
    exact hW_ge.trans (le_ciSup hbdd ⟨τ, hτ_pos⟩)
  by_contra! hlt
  set S : ℝ := ⨆ u : Set.Ioi (0 : ℝ), W_slab n u
  have hprod_pos : 0 < kappa_n n * beta_n n := mul_pos hk hb
  have hL_eq : ((L + 1) / 2) * (2 * kappa_n n * beta_n n) = kappa_n n * beta_n n * (L + 1) := by
    ring
  rw [hL_eq] at hlt
  set τ0 : ℝ := max (L / 2) ((S / (kappa_n n * beta_n n) - 1 + L) / 2)
  have hS_div_lt : S / (kappa_n n * beta_n n) - 1 < L := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hprod_pos]
    linarith
  have hτ0_mem : τ0 ∈ Set.Ioo (0 : ℝ) L := by
    refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  have hle_S := h_tau_lb τ0 hτ0_mem
  have hτ0_ge : (S / (kappa_n n * beta_n n) - 1 + L) / 2 ≤ τ0 := le_max_right _ _
  have hgt_S : S < kappa_n n * beta_n n * (τ0 + 1) := by
    have h1 : S / (kappa_n n * beta_n n) < τ0 + 1 := by linarith
    have := (div_lt_iff₀ hprod_pos).mp h1
    linarith
  linarith

/-- **All-`n ≥ 2` Oblate-Slab Amplification Theorem:**
For every `n ≥ 2`,
`((√7 + 3) / 4) * (2 κ_n β_n) ≤ ⨆ τ > 0, (1/2) κ_n β_n τ · Vol_1{M_slab n > τ}`. -/
theorem all_n_oblate_slab_amplification {n : ℕ} (hn : 2 ≤ n) :
    ((Real.sqrt 7 + 3) / 4) * (2 * kappa_n n * beta_n n) ≤
      ⨆ τ ∈ Set.Ioi (0 : ℝ), (1 / 2) * kappa_n n * beta_n n * τ *
        (volume {x : ℝ | τ < M_slab n x}).toReal := by
  have hL_pos : 0 < (Real.sqrt 7 + 1) / 2 := by positivity
  have h := sup_W_slab_ge_of_interior_lb hn hL_pos (fun _ hx =>
    sqrt_seven_add_one_div_two_le_M_slab hn hx)
  have heq : (((Real.sqrt 7 + 1) / 2 + 1) / 2) = (Real.sqrt 7 + 3) / 4 := by ring
  rwa [heq] at h

/-- Quantitative rational lower bound `1.4114 < (√7 + 3) / 4`. -/
theorem sqrt_seven_add_three_div_four_gt :
    (14114 / 10000 : ℝ) < (Real.sqrt 7 + 3) / 4 := by
  have hs7 : (26456 / 10000 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-! ### 3.4. Sharp `n ≥ 8` & `n ≥ 9` Strict Amplification -/

/-- Quadratic symmetric Taylor/convexity inequality
`(1 + u)^p + (1 - u)^p ≥ 2 + p (p - 1) u²` for all `3 ≤ p` and `u ∈ [0, 1)`. -/
theorem rpow_add_sub_ge_two_add_quad {p u : ℝ} (hp : 3 ≤ p) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    2 + p * (p - 1) * u ^ 2 ≤ (1 + u) ^ p + (1 - u) ^ p := by
  let g2 : ℝ → ℝ := fun t => p * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2) - 2)
  let g2' : ℝ → ℝ := fun t =>
    p * (p - 1) * (p - 2) * ((1 + t) ^ (p - 3) - (1 - t) ^ (p - 3))
  have hg2_deriv : ∀ t ∈ Icc 0 u, HasDerivAt g2 (g2' t) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2, hu.2]
    have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p - 2) (Or.inl h1)
    have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 2) (Or.inl h2)
    refine (((hd1.fun_add hd2).sub_const 2).const_mul (p * (p - 1))).congr_deriv ?_
    have hp3 : p - 2 - 1 = p - 3 := by ring
    dsimp [g2']; rw [hp3]; ring
  have hg2'_nn : ∀ t ∈ Icc 0 u, 0 ≤ g2' t := by
    intro t ht
    dsimp [g2']
    have hle : (1 - t) ^ (p - 3) ≤ (1 + t) ^ (p - 3) :=
      Real.rpow_le_rpow (by linarith [ht.2, hu.2]) (by linarith [ht.1]) (by linarith)
    have hc : 0 ≤ p * (p - 1) * (p - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    exact mul_nonneg hc (sub_nonneg.mpr hle)
  have hg2_nn : ∀ t ∈ Icc 0 u, 0 ≤ g2 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (by norm_num [g2])
      (fun s hs => hg2_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hg2'_nn s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  let g1 : ℝ → ℝ := fun t => p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) - 2 * p * (p - 1) * t
  have hg1_deriv : ∀ t ∈ Icc 0 u, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2, hu.2]
    have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p - 1) (Or.inl h1)
    have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 1) (Or.inl h2)
    have hlin := (hasDerivAt_id' t).const_mul (2 * p * (p - 1))
    refine (((hd1.fun_sub hd2).const_mul p).fun_sub hlin).congr_deriv ?_
    have hp2 : p - 1 - 1 = p - 2 := by ring
    dsimp [g2]; rw [hp2]; ring
  have hg1_nn : ∀ t ∈ Icc 0 u, 0 ≤ g1 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (by norm_num [g1])
      (fun s hs => hg1_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hg2_nn s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  let g0 : ℝ → ℝ := fun t => (1 + t) ^ p + (1 - t) ^ p - (2 + p * (p - 1) * t ^ 2)
  have hg0_deriv : ∀ t ∈ Icc 0 u, HasDerivAt g0 (g1 t) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2, hu.2]
    have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p) (Or.inl h1)
    have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p) (Or.inl h2)
    have hquad := (((hasDerivAt_id' t).fun_pow 2).const_mul (p * (p - 1))).const_add 2
    exact ((hd1.fun_add hd2).fun_sub hquad).congr_deriv (by dsimp [g1]; norm_num; ring)
  have hres := nonneg_of_hasDerivAt_nonneg (by norm_num [g0]) hg0_deriv hg1_nn ⟨hu.1, le_rfl⟩
  dsimp [g0] at hres; linarith

/-- Cubic Taylor lower bound `(1 - w)^p ≥ 1 - p w + (p(p-1)/2) w² - (p(p-1)(p-2)/6) w³`
for `3 ≤ p` and `w ∈ [0, 1)`. -/
private lemma rpow_one_sub_ge_cubic {p w : ℝ} (hp : 3 ≤ p) (hw : w ∈ Set.Ico (0 : ℝ) 1) :
    1 - p * w + (p * (p - 1) / 2) * w ^ 2 - (p * (p - 1) * (p - 2) / 6) * w ^ 3 ≤
      (1 - w) ^ p := by
  let h3 : ℝ → ℝ := fun t => p * (p - 1) * (p - 2) * (1 - (1 - t) ^ (p - 3))
  let h3' : ℝ → ℝ := fun t => p * (p - 1) * (p - 2) * (p - 3) * (1 - t) ^ (p - 4)
  have hh3_deriv : ∀ t ∈ Icc 0 w, HasDerivAt h3 (h3' t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hw.2]
    have hd := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 3) (Or.inl h1t)
    refine ((hd.const_sub 1).const_mul (p * (p - 1) * (p - 2))).congr_deriv ?_
    have hp4 : p - 3 - 1 = p - 4 := by ring
    dsimp [h3']; rw [hp4]; ring
  have hh3'_nn : ∀ t ∈ Icc 0 w, 0 ≤ h3' t := by
    intro t ht
    dsimp [h3']
    have hpos : 0 < (1 - t) ^ (p - 4) := Real.rpow_pos_of_pos (by linarith [ht.2, hw.2]) _
    have hc : 0 ≤ p * (p - 1) * (p - 2) * (p - 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact mul_nonneg hc hpos.le
  have hh3_nn : ∀ t ∈ Icc 0 w, 0 ≤ h3 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (by norm_num [h3])
      (fun s hs => hh3_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hh3'_nn s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  let h2 : ℝ → ℝ := fun t =>
    p * (p - 1) * (1 - t) ^ (p - 2) - p * (p - 1) + p * (p - 1) * (p - 2) * t
  have hh2_deriv : ∀ t ∈ Icc 0 w, HasDerivAt h2 (h3 t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hw.2]
    have hd := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 2) (Or.inl h1t)).const_mul
      (p * (p - 1))
    have hlin := (hasDerivAt_id' t).const_mul (p * (p - 1) * (p - 2))
    refine ((hd.sub_const (p * (p - 1))).fun_add hlin).congr_deriv ?_
    have hp3 : p - 2 - 1 = p - 3 := by ring
    dsimp [h3]; rw [hp3]; ring
  have hh2_nn : ∀ t ∈ Icc 0 w, 0 ≤ h2 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (by norm_num [h2])
      (fun s hs => hh2_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hh3_nn s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  let h1 : ℝ → ℝ := fun t =>
    -p * (1 - t) ^ (p - 1) + p - p * (p - 1) * t + (p * (p - 1) * (p - 2) / 2) * t ^ 2
  have hh1_deriv : ∀ t ∈ Icc 0 w, HasDerivAt h1 (h2 t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hw.2]
    have hd := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p - 1) (Or.inl h1t)).const_mul (-p)
    have hlin := (hasDerivAt_id' t).const_mul (p * (p - 1))
    have hquad := ((hasDerivAt_id' t).fun_pow 2).const_mul (p * (p - 1) * (p - 2) / 2)
    refine (((hd.add_const p).fun_sub hlin).fun_add hquad).congr_deriv ?_
    have hp2 : p - 1 - 1 = p - 2 := by ring
    dsimp [h2]; rw [hp2]; norm_num; ring
  have hh1_nn : ∀ t ∈ Icc 0 w, 0 ≤ h1 t := fun t ht =>
    nonneg_of_hasDerivAt_nonneg (by norm_num [h1])
      (fun s hs => hh1_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hh2_nn s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  let h0 : ℝ → ℝ := fun t =>
    (1 - t) ^ p - (1 - p * t + (p * (p - 1) / 2) * t ^ 2 - (p * (p - 1) * (p - 2) / 6) * t ^ 3)
  have hh0_deriv : ∀ t ∈ Icc 0 w, HasDerivAt h0 (h1 t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hw.2]
    have hd := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p) (Or.inl h1t)
    have hp_poly := ((((hasDerivAt_id' t).const_mul p).const_sub 1).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul (p * (p - 1) / 2))).fun_sub
      (((hasDerivAt_id' t).fun_pow 3).const_mul (p * (p - 1) * (p - 2) / 6))
    exact (hd.fun_sub hp_poly).congr_deriv (by dsimp [h1]; norm_num; ring)
  have hres := nonneg_of_hasDerivAt_nonneg (by norm_num [h0]) hh0_deriv hh1_nn ⟨hw.1, le_rfl⟩
  dsimp [h0] at hres; linarith

/-- Pure algebraic degree-4 lower bound on `1 / √(1 - t)` for `t ∈ [0, 1)`. -/
private lemma inv_sqrt_one_sub_ge_quartic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4 ≤
      1 / Real.sqrt (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsqrt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  rw [le_div_iff₀ hsqrt_pos]
  set P : ℝ := 1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4
  have hP_pos : 0 ≤ P := by dsimp [P]; positivity
  have hsq_le : (P * Real.sqrt (1 - t)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t.le]
    have hid : 1 ^ 2 - P ^ 2 * (1 - t) =
        (63 / 128) * t ^ 5 + (105 / 512) * t ^ 6 + (135 / 1024) * t ^ 7 +
          (1575 / 16384) * t ^ 8 + (1225 / 16384) * t ^ 9 := by
      dsimp [P]; ring
    have hrem : 0 ≤ 1 ^ 2 - P ^ 2 * (1 - t) := by rw [hid]; positivity
    linarith
  nlinarith [mul_nonneg hP_pos hsqrt_pos.le]

private lemma cub_w_mono_in_N {N0 N t : ℝ} (hN0 : 9 ≤ N0) (hN : N0 ≤ N)
    (_ht0 : 0 ≤ t) (ht_qtr : t ≤ 1 / 4) :
    ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
        ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) / (1 - t) ^ 3 ≤
      ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N - 2) / (2 * N)) * t ^ 2 * (1 - t) -
        ((N - 2) * (N - 4) / (6 * N ^ 2)) * t ^ 3) / (1 - t) ^ 3 := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hN0_pos : 0 < N0 := by linarith
  have hN_pos : 0 < N := by linarith
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg h1t_pos.le 3)
  have hdiff :
      ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N - 2) / (2 * N)) * t ^ 2 * (1 - t) -
          ((N - 2) * (N - 4) / (6 * N ^ 2)) * t ^ 3) -
        ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
          ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) =
      ((N - N0) * t ^ 2 / (3 * N ^ 2 * N0 ^ 2)) *
        (3 * N * N0 * (1 - 2 * t) + 4 * t * (N + N0)) := by
    field_simp; ring
  have hpos_rhs : 0 ≤ ((N - N0) * t ^ 2 / (3 * N ^ 2 * N0 ^ 2)) *
      (3 * N * N0 * (1 - 2 * t) + 4 * t * (N + N0)) := by
    refine mul_nonneg ?_ ?_
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg t)) (by positivity)
    · have : 0 ≤ 1 - 2 * t := by linarith
      positivity
  linarith

private lemma cub_w_nonneg {N0 t : ℝ} (hN0 : 9 ≤ N0) (ht0 : 0 ≤ t) (ht_qtr : t ≤ 1 / 4) :
    0 ≤ ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
        ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) / (1 - t) ^ 3 := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hN0_pos : 0 < N0 := by linarith
  refine div_nonneg ?_ (pow_nonneg h1t_pos.le 3)
  have hmain : 0 ≤ (1 - t) ^ 3 - t * (1 - t) ^ 2 := by
    have : (1 - t) ^ 3 - t * (1 - t) ^ 2 = (1 - 2 * t) * (1 - t) ^ 2 := by ring
    rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
  have hquad_cub : 0 ≤ ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
      ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3 := by
    have heq : ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
        ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3 =
        ((N0 - 2) * t ^ 2 / (6 * N0 ^ 2)) * (3 * N0 * (1 - t) - (N0 - 4) * t) := by
      field_simp; ring
    rw [heq]
    refine mul_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg t)) (by positivity)) ?_
    have hsub : 3 * N0 * (1 - t) - (N0 - 4) * t = N0 * (3 - 4 * t) + 4 * t := by ring
    have h34 : 0 ≤ 3 - 4 * t := by linarith
    rw [hsub]; positivity
  linarith

private lemma quad_u_mono_in_N {N0 N t : ℝ} (hN0 : 9 ≤ N0) (hN : N0 ≤ N)
    (ht0 : 0 ≤ t) (ht_qtr : t ≤ 1 / 4) :
    (2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) / (N0 - (N0 + 2) * t) ^ 2 ≤
      (2 * (N - (N + 2) * t) ^ 2 + N * (N - 2) * t) / (N - (N + 2) * t) ^ 2 := by
  have hM0_pos : 0 < N0 - (N0 + 2) * t := by
    have : (N0 + 2) * t ≤ (N0 + 2) * (1 / 4) := mul_le_mul_of_nonneg_left ht_qtr (by linarith)
    linarith
  have hM_pos : 0 < N - (N + 2) * t := by
    have : (N + 2) * t ≤ (N + 2) * (1 / 4) := mul_le_mul_of_nonneg_left ht_qtr (by linarith)
    linarith
  rw [div_le_div_iff₀ (pow_pos hM0_pos 2) (pow_pos hM_pos 2)]
  have hdiff :
      (2 * (N - (N + 2) * t) ^ 2 + N * (N - 2) * t) * (N0 - (N0 + 2) * t) ^ 2 -
        (2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) * (N - (N + 2) * t) ^ 2 =
      t * (N - N0) * (2 * N * N0 * (1 - t) * (1 - 3 * t) + 4 * t ^ 2 * (N + N0 - 2)) := by
    ring
  have h1 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ 1 - 3 * t := by linarith
  have hN_pos : 0 ≤ N := by linarith
  have hN0_pos : 0 ≤ N0 := by linarith
  have hsum : 0 ≤ N + N0 - 2 := by linarith
  have hsub : 0 ≤ N - N0 := sub_nonneg.mpr hN
  have hnn : 0 ≤ t * (N - N0) *
      (2 * N * N0 * (1 - t) * (1 - 3 * t) + 4 * t ^ 2 * (N + N0 - 2)) := by
    positivity
  linarith

/-- Exact rational lower bound on `slabSheetVal n x (√((n + 2) (1 - x²)))` for `x ∈ [0, 1/2]`
and `n ≥ 8`, together with monotonicity in `N = n + 1`. -/
private lemma slab_scale_one_sub_sq_rational_lb {n : ℕ} (hn : 8 ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) {N0 : ℝ} (hN0_ge : 9 ≤ N0)
    (hN0_le : N0 ≤ (n : ℝ) + 1) :
    let t := x ^ 2
    (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
      (((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
          ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) / (1 - t) ^ 3) *
      ((2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) / (N0 - (N0 + 2) * t) ^ 2) ≤
      M_slab n x := by
  intro t
  have hn_real : (8 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; linarith
  set p : ℝ := N / 2
  have hp_ge3 : 3 ≤ p := by dsimp [p, N]; linarith
  have ht0 : 0 ≤ t := sq_nonneg x
  have ht_qtr : t ≤ 1 / 4 := by dsimp [t]; nlinarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hx1 : x ≠ 1 := by linarith
  have hx2 : x ≠ -1 := by linarith
  set s : ℝ := Real.sqrt (((n : ℝ) + 2) * (1 - t))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (by positivity) h1t_pos)
  have hs_sq : s ^ 2 = ((n : ℝ) + 2) * (1 - t) :=
    Real.sq_sqrt (mul_pos (by positivity) h1t_pos).le
  set M : ℝ := N - (N + 2) * t
  have hM_pos : 0 < M := by
    dsimp [M]
    have : (N + 2) * t ≤ (N + 2) * (1 / 4) := mul_le_mul_of_nonneg_left ht_qtr (by linarith)
    linarith
  set u : ℝ := 2 * x / M
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by dsimp [u]; positivity, ?_⟩
    dsimp [u, M]
    rw [div_lt_one hM_pos]
    have : (N + 2) * t ≤ (N + 2) / 4 := by nlinarith
    linarith
  set w : ℝ := 2 * t / (N * (1 - t))
  have hw_mem : w ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by dsimp [w]; positivity, ?_⟩
    dsimp [w]
    rw [div_lt_one (mul_pos hN_pos h1t_pos)]
    nlinarith
  have h_sheet1 : s ^ 2 - (1 - x) ^ 2 = M * (1 + u) := by
    have hu_mul : M * (1 + u) = M + 2 * x := by
      dsimp [u]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hM_pos.ne']
    rw [hu_mul, hs_sq]
    dsimp [M, N, t]
    ring
  have h_sheet2 : s ^ 2 - (1 + x) ^ 2 = M * (1 - u) := by
    have hu_mul : M * (1 - u) = M - 2 * x := by
      dsimp [u]
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hM_pos.ne']
    rw [hu_mul, hs_sq]
    dsimp [M, N, t]
    ring
  have hs1_pos : 0 < M * (1 + u) := mul_pos hM_pos (by linarith [hu_mem.1])
  have hs2_pos : 0 < M * (1 - u) := mul_pos hM_pos (by linarith [hu_mem.2])
  have hM_rel : M = N * (1 - t) * (1 - w) := by
    have h1t_ne : 1 - t ≠ 0 := h1t_pos.ne'
    dsimp [M, w]; field_simp; ring
  have hval : slabSheetVal n x s =
      (1 / Real.sqrt (1 - t)) * (1 - w) ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by
    unfold slabSheetVal
    change (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / N ^ p) * s ^ (-((n : ℝ) + 2)) *
        ((max (s ^ 2 - (1 - x) ^ 2) 0) ^ p + (max (s ^ 2 - (1 + x) ^ 2) 0) ^ p) = _
    rw [h_sheet1, h_sheet2, max_eq_left hs1_pos.le, max_eq_left hs2_pos.le,
      Real.mul_rpow hM_pos.le (by linarith [hu_mem.1]),
      Real.mul_rpow hM_pos.le (by linarith [hu_mem.2])]
    have hMp : M ^ p = N ^ p * (1 - t) ^ p * (1 - w) ^ p := by
      rw [hM_rel, Real.mul_rpow (mul_pos hN_pos h1t_pos).le (by linarith [hw_mem.2]),
        Real.mul_rpow hN_pos.le h1t_pos.le]
    have hs_pow : s ^ (-((n : ℝ) + 2)) =
        ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 - t) ^ (-(((n : ℝ) + 2) / 2)) := by
      dsimp [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos (by positivity) h1t_pos).le,
        Real.mul_rpow (by positivity) h1t_pos.le]
      congr 2 <;> ring
    have ht_pow : (1 - t) ^ (-(((n : ℝ) + 2) / 2)) * (1 - t) ^ p = 1 / Real.sqrt (1 - t) := by
      rw [← Real.rpow_add h1t_pos]
      have hexp : -(((n : ℝ) + 2) / 2) + p = -(1 / 2 : ℝ) := by dsimp [p, N]; ring
      rw [hexp, Real.rpow_neg h1t_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn2_cancel : ((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) *
        ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) = 1 := by
      rw [Real.rpow_neg hn2_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn2_pos _).ne']
    have hN_ne : N ^ p ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    rw [hs_pow, hMp]
    calc
      (((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) / N ^ p) *
          (((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2)) * (1 - t) ^ (-(((n : ℝ) + 2) / 2))) *
          (N ^ p * (1 - t) ^ p * (1 - w) ^ p * (1 + u) ^ p +
            N ^ p * (1 - t) ^ p * (1 - w) ^ p * (1 - u) ^ p)
        = ((((n : ℝ) + 2) ^ (((n : ℝ) + 2) / 2) * ((n : ℝ) + 2) ^ (-(((n : ℝ) + 2) / 2))) *
            (N ^ p / N ^ p)) *
            ((1 - t) ^ (-(((n : ℝ) + 2) / 2)) * (1 - t) ^ p) *
            (1 - w) ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by ring
      _ = (1 / Real.sqrt (1 - t)) * (1 - w) ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by
          rw [hn2_cancel, div_self hN_ne, one_mul, one_mul, ht_pow]
  have hf1 := inv_sqrt_one_sub_ge_quartic ht0 (by linarith)
  have hf2_N := rpow_one_sub_ge_cubic hp_ge3 hw_mem
  have h1t_ne : 1 - t ≠ 0 := h1t_pos.ne'
  have hcub_eq : 1 - p * w + (p * (p - 1) / 2) * w ^ 2 - (p * (p - 1) * (p - 2) / 6) * w ^ 3 =
      ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N - 2) / (2 * N)) * t ^ 2 * (1 - t) -
        ((N - 2) * (N - 4) / (6 * N ^ 2)) * t ^ 3) / (1 - t) ^ 3 := by
    dsimp [p, w]
    field_simp
    ring
  rw [hcub_eq] at hf2_N
  have hf2 : ((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
      ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) / (1 - t) ^ 3 ≤ (1 - w) ^ p :=
    (cub_w_mono_in_N hN0_ge hN0_le ht0 ht_qtr).trans hf2_N
  have hf3_N := rpow_add_sub_ge_two_add_quad hp_ge3 hu_mem
  have hquad_eq : 2 + p * (p - 1) * u ^ 2 =
      (2 * (N - (N + 2) * t) ^ 2 + N * (N - 2) * t) / (N - (N + 2) * t) ^ 2 := by
    have hu2 : u ^ 2 * M ^ 2 = 4 * t := by
      dsimp [u, t]
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hM_pos 2).ne']
      ring
    rw [eq_div_iff (pow_pos hM_pos 2).ne']
    change (2 + p * (p - 1) * u ^ 2) * M ^ 2 = 2 * M ^ 2 + N * (N - 2) * t
    calc
      (2 + p * (p - 1) * u ^ 2) * M ^ 2
        = 2 * M ^ 2 + p * (p - 1) * (u ^ 2 * M ^ 2) := by ring
      _ = 2 * M ^ 2 + N * (N - 2) * t := by
          rw [hu2]; dsimp [p]; ring
  rw [hquad_eq] at hf3_N
  have hf3 : (2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) / (N0 - (N0 + 2) * t) ^ 2 ≤
      (1 + u) ^ p + (1 - u) ^ p :=
    (quad_u_mono_in_N hN0_ge hN0_le ht0 ht_qtr).trans hf3_N
  have h2_nn := cub_w_nonneg hN0_ge ht0 ht_qtr
  have h3_nn : 0 ≤ (2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) /
      (N0 - (N0 + 2) * t) ^ 2 := by
    refine div_nonneg ?_ (sq_nonneg _)
    have hN0_pos : 0 ≤ N0 := by linarith
    have hN0_2 : 0 ≤ N0 - 2 := by linarith
    positivity
  calc
    (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
        (((1 - t) ^ 3 - t * (1 - t) ^ 2 + ((N0 - 2) / (2 * N0)) * t ^ 2 * (1 - t) -
            ((N0 - 2) * (N0 - 4) / (6 * N0 ^ 2)) * t ^ 3) / (1 - t) ^ 3) *
        ((2 * (N0 - (N0 + 2) * t) ^ 2 + N0 * (N0 - 2) * t) / (N0 - (N0 + 2) * t) ^ 2)
      ≤ (1 / Real.sqrt (1 - t)) * (1 - w) ^ p * ((1 + u) ^ p + (1 - u) ^ p) :=
        mul_le_mul (mul_le_mul hf1 hf2 h2_nn (by positivity)) hf3 h3_nn
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hw_mem.2]) _))
    _ = slabSheetVal n x s := hval.symm
    _ ≤ M_slab n x := le_M_slab_of_pos n hx1 hx2 hs_pos

/-- Uniform interior bound `1961 / 1000 ≤ M_slab n x` across `x ∈ [0, 1)` for all `n ≥ 8`. -/
theorem M_slab_ge_1961_div_1000_of_ge_eight {n : ℕ} (hn : 8 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1961 / 1000 : ℝ) ≤ M_slab n x := by
  by_cases hcut : (4901 / 10000 : ℝ) ≤ x
  · calc
      (1961 / 1000 : ℝ) ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ (sub_pos.mpr hx.2)]
        linarith
      _ ≤ M_slab n x := one_div_one_sub_le_M_slab n hx
  · push Not at hcut
    have hx_half : x ≤ 1 / 2 := by linarith
    have hn_r : (9 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (8 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hrat := slab_scale_one_sub_sq_rational_lb hn hx.1 hx_half le_rfl hn_r
    refine le_trans ?_ hrat
    set t : ℝ := x ^ 2
    have ht0 : 0 ≤ t := sq_nonneg x
    have ht_qtr : t ≤ 1 / 4 := by dsimp [t]; nlinarith [hx.1]
    have h1t : 0 < 1 - t := by linarith
    have hM9 : 0 < 9 - 11 * t := by linarith
    set u : ℝ := 4 * t
    set v : ℝ := 1 - 4 * t
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hden_pos : 0 < (1 - t) ^ 3 * (9 - (9 + 2 : ℝ) * t) ^ 2 := by
      have : 0 < 9 - (9 + 2 : ℝ) * t := by linarith
      positivity
    suffices hnum : (1961 / 1000 : ℝ) * ((1 - t) ^ 3 * (9 - (9 + 2 : ℝ) * t) ^ 2) ≤
        (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
          ((1 - t) ^ 3 - t * (1 - t) ^ 2 + (((9 : ℝ) - 2) / (2 * 9)) * t ^ 2 * (1 - t) -
            (((9 : ℝ) - 2) * (9 - 4) / (6 * 9 ^ 2)) * t ^ 3) *
          (2 * (9 - (9 + 2) * t) ^ 2 + 9 * (9 - 2) * t) by
      have hdiv := (le_div_iff₀ hden_pos).mpr hnum
      refine hdiv.trans_eq ?_
      have h1t_ne : 1 - t ≠ 0 := h1t.ne'
      have hM9_ne : 9 - (9 + 2 : ℝ) * t ≠ 0 := by linarith
      field_simp
    have hbernstein :
        (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
          ((1 - t) ^ 3 - t * (1 - t) ^ 2 + (((9 : ℝ) - 2) / (2 * 9)) * t ^ 2 * (1 - t) -
            (((9 : ℝ) - 2) * (9 - 4) / (6 * 9 ^ 2)) * t ^ 3) *
          (2 * (9 - (9 + 2) * t) ^ 2 + 9 * (9 - 2) * t) -
        (1961 / 1000 : ℝ) * ((1 - t) ^ 3 * (9 - (9 + 2 : ℝ) * t) ^ 2) =
        (3159 / 1000) * v ^ 9 + (3141 / 160) * u * v ^ 8 +
          (207957 / 4000) * u ^ 2 * v ^ 7 + (3656527 / 48000) * u ^ 3 * v ^ 6 +
          (3704356721 / 55296000) * u ^ 4 * v ^ 5 +
          (142438570111 / 3981312000) * u ^ 5 * v ^ 4 +
          (59242906261 / 5308416000) * u ^ 6 * v ^ 3 +
          (26422213087 / 14155776000) * u ^ 7 * v ^ 2 +
          (573468329 / 3397386240) * u ^ 8 * v +
          (24845 / 1572864) * u ^ 9 := by
      dsimp [u, v]; ring
    have hpos_rhs : 0 ≤ (3159 / 1000) * v ^ 9 + (3141 / 160) * u * v ^ 8 +
        (207957 / 4000) * u ^ 2 * v ^ 7 + (3656527 / 48000) * u ^ 3 * v ^ 6 +
        (3704356721 / 55296000) * u ^ 4 * v ^ 5 +
        (142438570111 / 3981312000) * u ^ 5 * v ^ 4 +
        (59242906261 / 5308416000) * u ^ 6 * v ^ 3 +
        (26422213087 / 14155776000) * u ^ 7 * v ^ 2 +
        (573468329 / 3397386240) * u ^ 8 * v +
        (24845 / 1572864) * u ^ 9 := by positivity
    linarith

/-- Uniform interior bound `1965 / 1000 ≤ M_slab n x` across `x ∈ [0, 1)` for all `n ≥ 9`. -/
theorem M_slab_ge_1965_div_1000_of_ge_nine {n : ℕ} (hn : 9 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1965 / 1000 : ℝ) ≤ M_slab n x := by
  by_cases hcut : (492 / 1000 : ℝ) ≤ x
  · calc
      (1965 / 1000 : ℝ) ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ (sub_pos.mpr hx.2)]
        linarith
      _ ≤ M_slab n x := one_div_one_sub_le_M_slab n hx
  · push Not at hcut
    have hx_half : x ≤ 1 / 2 := by linarith
    have hn8 : 8 ≤ n := by omega
    have hn_r : (10 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (9 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hrat := slab_scale_one_sub_sq_rational_lb hn8 hx.1 hx_half (by norm_num : (9 : ℝ) ≤ 10)
      hn_r
    refine le_trans ?_ hrat
    set t : ℝ := x ^ 2
    have ht0 : 0 ≤ t := sq_nonneg x
    have ht_qtr : t ≤ 1 / 4 := by dsimp [t]; nlinarith [hx.1]
    have h1t : 0 < 1 - t := by linarith
    have hM10 : 0 < 10 - 12 * t := by linarith
    set u : ℝ := 4 * t
    set v : ℝ := 1 - 4 * t
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hden_pos : 0 < (1 - t) ^ 3 * (10 - (10 + 2 : ℝ) * t) ^ 2 := by
      have : 0 < 10 - (10 + 2 : ℝ) * t := by linarith
      positivity
    suffices hnum : (1965 / 1000 : ℝ) * ((1 - t) ^ 3 * (10 - (10 + 2 : ℝ) * t) ^ 2) ≤
        (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
          ((1 - t) ^ 3 - t * (1 - t) ^ 2 + (((10 : ℝ) - 2) / (2 * 10)) * t ^ 2 * (1 - t) -
            (((10 : ℝ) - 2) * (10 - 4) / (6 * 10 ^ 2)) * t ^ 3) *
          (2 * (10 - (10 + 2) * t) ^ 2 + 10 * (10 - 2) * t) by
      have hdiv := (le_div_iff₀ hden_pos).mpr hnum
      refine hdiv.trans_eq ?_
      have h1t_ne : 1 - t ≠ 0 := h1t.ne'
      have hM10_ne : 10 - (10 + 2 : ℝ) * t ≠ 0 := by linarith
      field_simp
    have hbernstein :
        (1 + (1 / 2) * t + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3 + (35 / 128) * t ^ 4) *
          ((1 - t) ^ 3 - t * (1 - t) ^ 2 + (((10 : ℝ) - 2) / (2 * 10)) * t ^ 2 * (1 - t) -
            (((10 : ℝ) - 2) * (10 - 4) / (6 * 10 ^ 2)) * t ^ 3) *
          (2 * (10 - (10 + 2) * t) ^ 2 + 10 * (10 - 2) * t) -
        (1965 / 1000 : ℝ) * ((1 - t) ^ 3 * (10 - (10 + 2 : ℝ) * t) ^ 2) =
        (7 / 2) * v ^ 9 + (871 / 40) * u * v ^ 8 +
          (46347 / 800) * u ^ 2 * v ^ 7 + (27491 / 320) * u ^ 3 * v ^ 6 +
          (7956307 / 102400) * u ^ 4 * v ^ 5 +
          (9071729 / 204800) * u ^ 5 * v ^ 4 +
          (5294973 / 327680) * u ^ 6 * v ^ 3 +
          (642831 / 163840) * u ^ 7 * v ^ 2 +
          (2254467 / 3276800) * u ^ 8 * v +
          (980991 / 13107200) * u ^ 9 := by
      dsimp [u, v]; ring
    have hpos_rhs : 0 ≤ (7 / 2) * v ^ 9 + (871 / 40) * u * v ^ 8 +
        (46347 / 800) * u ^ 2 * v ^ 7 + (27491 / 320) * u ^ 3 * v ^ 6 +
        (7956307 / 102400) * u ^ 4 * v ^ 5 +
        (9071729 / 204800) * u ^ 5 * v ^ 4 +
        (5294973 / 327680) * u ^ 6 * v ^ 3 +
        (642831 / 163840) * u ^ 7 * v ^ 2 +
        (2254467 / 3276800) * u ^ 8 * v +
        (980991 / 13107200) * u ^ 9 := by positivity
    linarith

/-- **Sharp `n ≥ 8` Oblate-Ellipsoid Amplification Over Round Spheres:**
Across all dimensions `n ≥ 8`,
`(148 / 100) * (2 κ_n β_n) < ⨆ τ > 0, (1/2) κ_n β_n τ · Vol_1{M_slab n > τ}`,
strictly exceeding the round-sphere collar value `1 * (2 κ_n β_n)`. -/
theorem oblate_slab_amplification_gt_148_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    (148 / 100 : ℝ) * (2 * kappa_n n * beta_n n) <
      ⨆ τ ∈ Set.Ioi (0 : ℝ), (1 / 2) * kappa_n n * beta_n n * τ *
        (volume {x : ℝ | τ < M_slab n x}).toReal := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk : 0 < kappa_n n := kappa_n_pos hn1
  have hb : 0 < beta_n n := beta_n_pos n
  have hge := sup_W_slab_ge_of_interior_lb hn2 (by norm_num : (0 : ℝ) < 1961 / 1000)
    (fun _ hx => M_slab_ge_1961_div_1000_of_ge_eight hn hx)
  have hstrict : (148 / 100 : ℝ) * (2 * kappa_n n * beta_n n) <
      (((1961 / 1000 : ℝ) + 1) / 2) * (2 * kappa_n n * beta_n n) := by
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact hstrict.trans_le hge

/-- Strict amplification over the round-sphere collar benchmark `2 κ_n β_n` across all `n ≥ 8`. -/
theorem oblate_slab_strictly_beats_round_sphere_of_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    2 * kappa_n n * beta_n n <
      ⨆ τ ∈ Set.Ioi (0 : ℝ), (1 / 2) * kappa_n n * beta_n n * τ *
        (volume {x : ℝ | τ < M_slab n x}).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hk : 0 < kappa_n n := kappa_n_pos hn1
  have hb : 0 < beta_n n := beta_n_pos n
  have h1 : 2 * kappa_n n * beta_n n < (148 / 100 : ℝ) * (2 * kappa_n n * beta_n n) := by
    linarith [mul_pos hk hb]
  exact h1.trans (oblate_slab_amplification_gt_148_of_ge_eight hn)

/-- Sharp `> 1.4824` amplification for all `n ≥ 9`. -/
theorem oblate_slab_amplification_gt_14824_of_ge_nine {n : ℕ} (hn : 9 ≤ n) :
    (14824 / 10000 : ℝ) * (2 * kappa_n n * beta_n n) <
      ⨆ τ ∈ Set.Ioi (0 : ℝ), (1 / 2) * kappa_n n * beta_n n * τ *
        (volume {x : ℝ | τ < M_slab n x}).toReal := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk : 0 < kappa_n n := kappa_n_pos hn1
  have hb : 0 < beta_n n := beta_n_pos n
  have hge := sup_W_slab_ge_of_interior_lb hn2 (by norm_num : (0 : ℝ) < 1965 / 1000)
    (fun _ hx => M_slab_ge_1965_div_1000_of_ge_nine hn hx)
  have hstrict : (14824 / 10000 : ℝ) * (2 * kappa_n n * beta_n n) <
      (((1965 / 1000 : ℝ) + 1) / 2) * (2 * kappa_n n * beta_n n) := by
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact hstrict.trans_le hge

end EuclideanMaximal
