/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Orthogonal-Graph Tangent-Hyperplane Euclidean Transfer

Formalizes the orthogonal-graph tangent-hyperplane chart `Φ(w) = (√(1 - ‖w‖²), w)` from the open
unit ball `B_{ℝ^d}(0, 1)` onto the open northern hemisphere of `S^d ⊂ ℝ^{d+1}` (cf. P. M. Knopf,
*A variant of Hall's lemma and maximal functions on the unit n-sphere*, Ark. Mat. 24 (1986), no. 1,
103–118, pp. 116–118), together
with its exact Riemannian metric, inverse metric, coordinate Laplace–Beltrami operator, and sharp
constant-`1` Euclidean-to-sphere operator-norm transfers:

1. **Sherman–Morrison Metric, Inverse, & Determinant (`§1`):**
   * `graphMetric d w`: `g_{ij}(w) = δ_{ij} + w_i w_j / (1 - ‖w‖²)`.
   * `graphInvMetric d w`: `g^{ij}(w) = δ_{ij} - w_i w_j`.
   * `sherman_morrison_metric_inv`: `g(w) * g⁻¹(w) = 1 ∧ g⁻¹(w) * g(w) = 1` for `‖w‖ < 1`.
   * `det_graphInvMetric` (`det g⁻¹(w) = 1 - ‖w‖²`), `det_graphMetric`
     (`det g(w) = (1 - ‖w‖²)⁻¹`), and `fderiv_orthogonalGraphVec_inner`
     (`⟪∂_i Φ(w), ∂_j Φ(w)⟫ = g_{ij}(w)`).
2. **Coordinate & Intrinsic Laplace–Beltrami Identities (`§2`):**
   * Both the Riemannian divergence expression `√(1 - ‖w‖²) ∑_i ∂_i((1 - ‖w‖²)^{-1/2} ∑_j g^{ij} ∂_j h)`
     (`chartLaplaceBeltrami_eq_formula`) and the intrinsic great-circle Hessian trace on `S^d`
     applied to the degree-`0` radial lift `z ↦ h(‖z‖⁻¹ • z_tail)` at `Φ(w)`
     (`intrinsicLaplaceBeltrami_eq_formula`) equal
     `Δ_{ℝ^d} h(w) - ∑_{i,j} w_i w_j ∂_i ∂_j h(w) - d ∑_j w_j ∂_j h(w)`.
3. **Sharp `(1 + O(δ))` Surface-Measure Sandwich & Cap-to-Ball Transfers (`§§3–4`):**
   * For every `d ≥ 1`, `0 ≤ δ ≤ 1 / 4`, and measurable `A ⊆ closedBall 0 δ`,
     `(1 - 2 δ)^{d + 1} vol(A) ≤ σ(Φ(A)) ≤ (1 + 4 δ)^d vol(A)`.
   * Unconditional weak-`(1, 1)` norm transfer (`euclidean_weakL1_le_spherical_weakL1` and
     `c_d_le_spherical_weak_norm`): `c_d(ℝ^d) ≤ ‖ℳ_{S^d}‖_{L¹(S^d) → L^{1,∞}(S^d)}` with constant `1`
     for all `d ≥ 1`.
   * Unconditional strong-`(p, p)` norm transfer (`euclidean_Lp_le_spherical_Lp`):
     `‖ℳ_{ℝ^d}‖_{L^p → L^p} ≤ ‖ℳ_{S^d}‖_{L^p → L^p}` with constant `1` for all `d ≥ 1` and `1 ≤ p < ∞`.
   * Conditional short-time heat-maximal weak-`(1, 1)` transfer
     (`euclidean_heat_weakL1_le_spherical_of_blowup`) under the explicit `Prop` hypothesis
     `SphericalEuclideanHeatBlowup d`.
-/
import SphereOperators
import PureHeatKernel
import AngularHeat
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real NormedSpace
open scoped NNReal ENNReal Topology Pointwise RealInnerProductSpace Laplacian

namespace TangentPlaneTransfer

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## 1. Orthogonal-Graph Parameterization and Sherman–Morrison Metric -/

/-- Ambient orthogonal-graph vector `Φ(w) = (√(1 - ‖w‖²), w) ∈ ℝ^{d+1}` (`E (d + 1)`). -/
def orthogonalGraphVec (d : ℕ) (w : E d) : E (d + 1) :=
  WithLp.toLp 2 (Fin.cases (Real.sqrt (1 - ‖w‖ ^ 2)) (fun i => w.ofLp i))

theorem orthogonalGraphVec_split_fst (d : ℕ) (w : E d) :
    (CapCoordinates.split d (orthogonalGraphVec d w)).1 = Real.sqrt (1 - ‖w‖ ^ 2) := rfl

theorem orthogonalGraphVec_split_snd (d : ℕ) (w : E d) :
    (CapCoordinates.split d (orthogonalGraphVec d w)).2 = w := by
  ext i; rfl

theorem orthogonalGraphVec_norm {d : ℕ} {w : E d} (hw : ‖w‖ ≤ 1) :
    ‖orthogonalGraphVec d w‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    linarith
  have hsq : ‖orthogonalGraphVec d w‖ ^ 2 = 1 := by
    rw [CapCoordinates.split_norm, orthogonalGraphVec_split_fst, orthogonalGraphVec_split_snd,
      Real.sq_sqrt h1]
    ring
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (orthogonalGraphVec d w)])

/-- Orthogonal-graph chart `Φ : closedBall 0 1 → S^d` mapping `w` to `(√(1 - ‖w‖²), w)`. -/
def orthogonalGraph (d : ℕ) (w : E d) (hw : ‖w‖ ≤ 1) : sphere (0 : E (d + 1)) 1 :=
  ⟨orthogonalGraphVec d w, mem_sphere_zero_iff_norm.mpr (orthogonalGraphVec_norm hw)⟩

/-- Total extension of `orthogonalGraph` to `E d → S^d` via radial clamping outside the unit ball. -/
def totalGraphDirection (d : ℕ) (w : E d) : sphere (0 : E (d + 1)) 1 :=
  if hw : ‖w‖ ≤ 1 then orthogonalGraph d w hw
  else CapCoordinates.pole d

theorem totalGraphDirection_eq {d : ℕ} {w : E d} (hw : ‖w‖ ≤ 1) :
    totalGraphDirection d w = orthogonalGraph d w hw := by
  unfold totalGraphDirection
  simp [hw]

/-- Pullback Riemannian metric matrix `g_{ij}(w) = δ_{ij} + w_i w_j / (1 - ‖w‖²)` on `B_{ℝ^d}(0, 1)`. -/
def graphMetric (d : ℕ) (w : E d) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.of (fun i j => w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2))

/-- Inverse Riemannian metric matrix `g^{ij}(w) = δ_{ij} - w_i w_j` on `B_{ℝ^d}(0, 1)`. -/
def graphInvMetric (d : ℕ) (w : E d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.of (fun i j => w.ofLp i * w.ofLp j)

theorem norm_sq_eq_sum_ofLp {d : ℕ} (w : E d) :
    ∑ k : Fin d, (w.ofLp k) ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- **Sherman–Morrison Inverse Identity (`g(w) g⁻¹(w) = I_d = g⁻¹(w) g(w)`):**
For every `d : ℕ` and `w ∈ B_{ℝ^d}(0, 1)` (`‖w‖ < 1`), `graphInvMetric d w` is the exact two-sided
matrix inverse of `graphMetric d w`. -/
theorem sherman_morrison_metric_inv {d : ℕ} {w : E d} (hw : ‖w‖ < 1) :
    graphMetric d w * graphInvMetric d w = 1 ∧
      graphInvMetric d w * graphMetric d w = 1 := by
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  have hne : 1 - ‖w‖ ^ 2 ≠ 0 := h1.ne'
  have hsum : ∑ k : Fin d, w.ofLp k * w.ofLp k = ‖w‖ ^ 2 := by
    simpa [sq] using norm_sq_eq_sum_ofLp w
  constructor
  · ext i j
    simp only [graphMetric, graphInvMetric, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hexp : ∀ k : Fin d,
        ((if i = k then (1 : ℝ) else 0) + w.ofLp i * w.ofLp k / (1 - ‖w‖ ^ 2)) *
          ((if k = j then 1 else 0) - w.ofLp k * w.ofLp j) =
        (if k = i then (if i = j then (1 : ℝ) else 0) - w.ofLp i * w.ofLp j else 0) +
          (if k = j then w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2) else 0) -
          (w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2)) * (w.ofLp k * w.ofLp k) := by
      intro k
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp; ring
      · subst hik; simp [hkj]; ring
      · subst hkj; have hki : k ≠ i := Ne.symm hik; simp [hik, hki]; ring
      · have hki : k ≠ i := Ne.symm hik; simp [hik, hki, hkj]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring
  · ext i j
    simp only [graphMetric, graphInvMetric, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hexp : ∀ k : Fin d,
        ((if i = k then (1 : ℝ) else 0) - w.ofLp i * w.ofLp k) *
          ((if k = j then 1 else 0) + w.ofLp k * w.ofLp j / (1 - ‖w‖ ^ 2)) =
        (if k = i then (if i = j then (1 : ℝ) else 0) + w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2) else 0) -
          (if k = j then w.ofLp i * w.ofLp j else 0) -
          (w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2)) * (w.ofLp k * w.ofLp k) := by
      intro k
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp; ring
      · subst hik; simp [hkj]; ring
      · subst hkj; have hki : k ≠ i := Ne.symm hik; simp [hik, hki]; ring
      · have hki : k ≠ i := Ne.symm hik; simp [hik, hki, hkj]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]
    ring

/-- **Exact Determinant of `g⁻¹(w)` (`det(I_d - w wᵀ) = 1 - ‖w‖²`):** -/
theorem det_graphInvMetric (d : ℕ) (w : E d) :
    Matrix.det (graphInvMetric d w) = 1 - ‖w‖ ^ 2 := by
  have heq : graphInvMetric d w =
      1 + Matrix.replicateCol (Fin 1) (fun i => -w.ofLp i) *
        Matrix.replicateRow (Fin 1) (fun j => w.ofLp j) := by
    ext i j
    simp [graphInvMetric, Matrix.mul_apply, sub_eq_add_neg]
  rw [heq]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
    (fun i : Fin d => -w.ofLp i) (fun j : Fin d => w.ofLp j)).trans ?_
  simp only [dotProduct, mul_neg, Finset.sum_neg_distrib]
  have hsum : ∑ k : Fin d, w.ofLp k * w.ofLp k = ‖w‖ ^ 2 := by
    simpa [sq] using norm_sq_eq_sum_ofLp w
  linarith

/-- **Exact Determinant of `g(w)` (`det g(w) = (1 - ‖w‖²)⁻¹` and `√(det g(w)) = (1 - ‖w‖²)^{-1/2}`):** -/
theorem det_graphMetric {d : ℕ} {w : E d} (hw : ‖w‖ < 1) :
    Matrix.det (graphMetric d w) = (1 - ‖w‖ ^ 2)⁻¹ ∧
      Real.sqrt (Matrix.det (graphMetric d w)) = (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ := by
  have hmul := congrArg Matrix.det (sherman_morrison_metric_inv hw).1
  rw [Matrix.det_mul, det_graphInvMetric, Matrix.det_one] at hmul
  have hdet : Matrix.det (graphMetric d w) = (1 - ‖w‖ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  refine ⟨hdet, ?_⟩
  rw [hdet, Real.sqrt_inv]

/-- Fréchet derivative of `orthogonalGraphVec d` at `w` (`‖w‖ < 1`). -/
theorem hasFDerivAt_orthogonalGraphVec {d : ℕ} {w : E d} (hw : ‖w‖ < 1) :
    HasFDerivAt (orthogonalGraphVec d)
      ((WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
          Fin.cases (-(1 / Real.sqrt (1 - ‖w‖ ^ 2)) • innerSL ℝ w)
            (fun i => (EuclideanSpace.proj i : E d →L[ℝ] ℝ)) k)) w := by
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  have hsub : HasFDerivAt (fun x : E d => 1 - ‖x‖ ^ 2) (-(2 • innerSL ℝ w)) w :=
    ((hasFDerivAt_const (1 : ℝ) w).sub (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_fderiv
      (zero_sub _)
  have hsqrt : HasFDerivAt (fun x : E d => Real.sqrt (1 - ‖x‖ ^ 2))
      ((-(1 / Real.sqrt (1 - ‖w‖ ^ 2))) • innerSL ℝ w) w := by
    refine (hsub.sqrt h1.ne').congr_fderiv ?_
    ext u
    simp only [smul_apply, neg_apply, smul_eq_mul]
    field_simp [Real.sqrt_ne_zero'.mpr h1]
    ring
  have hpi : HasFDerivAt (fun x : E d =>
      (Fin.cases (Real.sqrt (1 - ‖x‖ ^ 2)) (fun i => x.ofLp i) : Fin (d + 1) → ℝ))
      (ContinuousLinearMap.pi fun k : Fin (d + 1) =>
        Fin.cases (-(1 / Real.sqrt (1 - ‖w‖ ^ 2)) • innerSL ℝ w)
          (fun i => (EuclideanSpace.proj i : E d →L[ℝ] ℝ)) k) w := by
    rw [hasFDerivAt_pi]
    intro k
    refine Fin.cases ?_ ?_ k
    · exact hsqrt
    · intro i
      exact (EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt
  exact (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    w hpi

/-- **Pullback Metric Identification (`⟪∂_i Φ(w), ∂_j Φ(w)⟫ = g_{ij}(w)`):** -/
theorem fderiv_orthogonalGraphVec_inner {d : ℕ} {w : E d} (hw : ‖w‖ < 1) (i j : Fin d) :
    ⟪fderiv ℝ (orthogonalGraphVec d) w (EuclideanSpace.single i 1),
      fderiv ℝ (orthogonalGraphVec d) w (EuclideanSpace.single j 1)⟫_ℝ =
      graphMetric d w i j := by
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  rw [(hasFDerivAt_orthogonalGraphVec hw).fderiv]
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  have h0 : ∀ k : Fin d,
      (((WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun m : Fin (d + 1) =>
          Fin.cases (-(1 / Real.sqrt (1 - ‖w‖ ^ 2)) • innerSL ℝ w)
            (fun r => (EuclideanSpace.proj r : E d →L[ℝ] ℝ)) m))
        (EuclideanSpace.single k 1)).ofLp 0 = -w.ofLp k / Real.sqrt (1 - ‖w‖ ^ 2) := by
    intro k
    change (-(1 / Real.sqrt (1 - ‖w‖ ^ 2))) * ⟪w, EuclideanSpace.single k 1⟫_ℝ = _
    rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    ring
  have hsucc : ∀ k r : Fin d,
      (((WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun m : Fin (d + 1) =>
          Fin.cases (-(1 / Real.sqrt (1 - ‖w‖ ^ 2)) • innerSL ℝ w)
            (fun s => (EuclideanSpace.proj s : E d →L[ℝ] ℝ)) m))
        (EuclideanSpace.single k 1)).ofLp r.succ = (if r = k then (1 : ℝ) else 0) := by
    intro k r
    change (EuclideanSpace.single k (1 : ℝ)).ofLp r = _
    simp [EuclideanSpace.single, eq_comm]
  simp only [RCLike.inner_apply, conj_trivial, h0, hsucc]
  have hkr : (∑ x : Fin d, (if x = j then (1 : ℝ) else 0) * (if x = i then 1 else 0)) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxj : x = j
      · subst hxj; simp [Ne.symm hij]
      · simp [hxj]
  have h0_prod : (-w.ofLp j / Real.sqrt (1 - ‖w‖ ^ 2)) * (-w.ofLp i / Real.sqrt (1 - ‖w‖ ^ 2)) =
      w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2) := by
    calc
      (-w.ofLp j / Real.sqrt (1 - ‖w‖ ^ 2)) * (-w.ofLp i / Real.sqrt (1 - ‖w‖ ^ 2))
        = (w.ofLp i * w.ofLp j) / (Real.sqrt (1 - ‖w‖ ^ 2) ^ 2) := by ring
      _ = w.ofLp i * w.ofLp j / (1 - ‖w‖ ^ 2) := by rw [Real.sq_sqrt h1.le]
  rw [hkr, h0_prod]
  simp [graphMetric, add_comm]

/-! ## 2. Coordinate and Intrinsic Laplace–Beltrami Operator Identity `(2.3)` -/

/-- Coordinate expression `(2.3)` for the spherical Laplace–Beltrami operator in the
orthogonal-graph chart `w ∈ B_{ℝ^d}(0, 1)`:
`Δ_{ℝ^d} h(w) - ∑_{i, j} w_i w_j ∂_i ∂_j h(w) - d ∑_j w_j ∂_j h(w)`. -/
def coordLaplaceBeltramiFormula (d : ℕ) (h : E d → ℝ) (w : E d) : ℝ :=
  Δ h w -
    (∑ i : Fin d, ∑ j : Fin d,
      w.ofLp i * w.ofLp j *
        iteratedFDeriv ℝ 2 h w ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) -
    (d : ℝ) * ∑ j : Fin d, w.ofLp j * fderiv ℝ h w (EuclideanSpace.single j 1)

/-- Riemannian divergence-form Laplace–Beltrami operator in the chart `w ∈ B_{ℝ^d}(0, 1)`:
`(1 / √(det g(w))) ∑_i ∂_i (√(det g(w)) ∑_j g^{ij}(w) ∂_j h(w))`. -/
def chartLaplaceBeltrami (d : ℕ) (h : E d → ℝ) (w : E d) : ℝ :=
  Real.sqrt (1 - ‖w‖ ^ 2) *
    ∑ i : Fin d,
      fderiv ℝ (fun u : E d =>
        (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
          ∑ j : Fin d, graphInvMetric d u i j * fderiv ℝ h u (EuclideanSpace.single j 1))
        w (EuclideanSpace.single i 1)

/-- Degree-`0` radial lift of `h : E d → ℝ` to `E (d + 1)` agreeing with `h` on `Φ(w)`:
`radialChartLift d h z = h (‖z‖⁻¹ • (split d z).2)`. -/
def radialChartLift (d : ℕ) (h : E d → ℝ) (z : E (d + 1)) : ℝ :=
  h (‖z‖⁻¹ • (CapCoordinates.split d z).2)

theorem radialChartLift_orthogonalGraph (d : ℕ) (h : E d → ℝ) {w : E d} (hw : ‖w‖ ≤ 1) :
    radialChartLift d h (orthogonalGraphVec d w) = h w := by
  unfold radialChartLift
  rw [orthogonalGraphVec_norm hw, inv_one, one_smul, orthogonalGraphVec_split_snd]

/-- Second derivative of a `C²` function along any `C²` curve `γ : ℝ → F` at `t = 0`. -/
private theorem curve_second_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : F → ℝ} {x v a : F} (hc : ContDiffAt ℝ 2 h x)
    {γ vel : ℝ → F} (hγ0 : γ 0 = x) (hv0 : vel 0 = v)
    (hγ : ∀ᶠ t in 𝓝 0, HasDerivAt γ (vel t) t) (hvel : HasDerivAt vel a 0) :
    deriv (deriv (fun t : ℝ => h (γ t))) 0 =
      iteratedFDeriv ℝ 2 h x ![v, v] + fderiv ℝ h x a := by
  have hγ_at0 : HasDerivAt γ v 0 := by
    rw [← hv0]; exact hγ.self_of_nhds
  have htends : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa [hγ0] using hγ_at0.continuousAt.tendsto
  obtain ⟨J, ⟨U, hU, der⟩, smooth⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hc
  have hje : J =ᶠ[𝓝 x] fderiv ℝ h := by
    filter_upwards [hU] with y hy using (der y hy).fderiv.symm
  have heq : deriv (fun t => h (γ t)) =ᶠ[𝓝 0] (fun t => J (γ t) (vel t)) := by
    filter_upwards [htends.eventually hU, hγ] with t ht hγt
    exact ((der _ ht).comp_hasDerivAt t hγt).deriv
  have hdJ := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hcp := (show HasFDerivAt J (fderiv ℝ J x) (γ 0) by simpa [hγ0] using hdJ).comp_hasDerivAt
    0 hγ_at0
  have hout := (hcp.clm_apply hvel).deriv
  simp only [Function.comp_apply] at hout
  rw [heq.deriv_eq, hout, iteratedFDeriv_two_apply, ← hje.fderiv_eq, hγ0, hv0, hje.eq_of_nhds]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem linear_expand_basis {d : ℕ} (L : E d →L[ℝ] ℝ) (u : E d) :
    L u = ∑ j : Fin d, u.ofLp j * L (EuclideanSpace.single j 1) := by
  have hu : u = ∑ j : Fin d, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.map_smul, smul_eq_mul]

private theorem bilinear_expand_basis {d : ℕ} (B : E d [×2]→L[ℝ] ℝ) (u : E d) :
    B ![u, u] = ∑ i : Fin d, ∑ j : Fin d,
      u.ofLp i * u.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  -- Use `B` as curried bilinear map `x ↦ (y ↦ B ![x, y])`:
  have hright : ∀ x : E d, B ![x, u] =
      ∑ j : Fin d, u.ofLp j * B ![x, EuclideanSpace.single j 1] := by
    intro x
    let Lx : E d →L[ℝ] ℝ := B.toContinuousLinearMap ![x, 0] 1
    have hLx : ∀ y : E d, Lx y = B ![x, y] := fun y => by
      dsimp [Lx]
      rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      congr 1; ext m; fin_cases m <;> rfl
    simpa [hLx] using linear_expand_basis Lx u
  have hleft : ∀ j : Fin d, B ![u, EuclideanSpace.single j 1] =
      ∑ i : Fin d, u.ofLp i * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    intro j
    let Lj : E d →L[ℝ] ℝ := B.toContinuousLinearMap ![0, EuclideanSpace.single j 1] 0
    have hLj : ∀ x : E d, Lj x = B ![x, EuclideanSpace.single j 1] := fun x => by
      dsimp [Lj]
      rw [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      congr 1; ext m; fin_cases m <;> rfl
    simpa [hLj] using linear_expand_basis Lj u
  rw [hright u]
  simp_rw [hleft, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Coordinate Laplace–Beltrami Divergence Identity `(2.3a)`:**
For every `d : ℕ`, `w ∈ B_{ℝ^d}(0, 1)`, and `h : E d → ℝ` that is `C²` at `w`,
`chartLaplaceBeltrami d h w = coordLaplaceBeltramiFormula d h w`. -/
theorem chartLaplaceBeltrami_eq_formula {d : ℕ} {h : E d → ℝ} {w : E d}
    (hw : ‖w‖ < 1) (hc : ContDiffAt ℝ 2 h w) :
    chartLaplaceBeltrami d h w = coordLaplaceBeltramiFormula d h w := by
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  have hsq_pos : 0 < Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr h1
  obtain ⟨J, ⟨U, hU, der⟩, smooth⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hc
  have hje : J =ᶠ[𝓝 w] fderiv ℝ h := by
    filter_upwards [hU] with y hy using (der y hy).fderiv.symm
  have hdJ : HasFDerivAt J (fderiv ℝ J w) w := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hinv_sqrt : HasFDerivAt (fun u : E d => (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹)
      ((1 / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) • innerSL ℝ w) w := by
    have hsub : HasFDerivAt (fun u : E d => 1 - ‖u‖ ^ 2) (-(2 • innerSL ℝ w)) w :=
      ((hasFDerivAt_const (1 : ℝ) w).sub (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_fderiv
        (zero_sub _)
    have hsqd : HasFDerivAt (fun u : E d => Real.sqrt (1 - ‖u‖ ^ 2))
        ((-(1 / Real.sqrt (1 - ‖w‖ ^ 2))) • innerSL ℝ w) w := by
      refine (hsub.sqrt h1.ne').congr_fderiv ?_
      ext u; simp only [smul_apply, neg_apply, smul_eq_mul]
      field_simp [hsq_pos.ne']; ring
    have hd_inv := (hasDerivAt_inv hsq_pos.ne').comp_hasFDerivAt w hsqd
    refine hd_inv.congr_fderiv ?_
    ext u
    simp only [smul_apply, smul_eq_mul]
    rw [Real.sq_sqrt h1.le]
    field_simp [hsq_pos.ne', h1.ne']
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun u : E d =>
        (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
          ∑ j : Fin d, graphInvMetric d u i j * fderiv ℝ h u (EuclideanSpace.single j 1))
        w (EuclideanSpace.single i 1) =
      (w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) *
          (∑ j : Fin d, graphInvMetric d w i j * fderiv ℝ h w (EuclideanSpace.single j 1)) +
        (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
          (∑ j : Fin d,
            (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) *
              fderiv ℝ h w (EuclideanSpace.single j 1) +
              graphInvMetric d w i j *
                iteratedFDeriv ℝ 2 h w ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) := by
    intro i
    let dJu : Fin d → (E d →L[ℝ] ℝ) := fun j =>
      (fderiv ℝ J w).flip (EuclideanSpace.single j 1)
    let dgij : Fin d → (E d →L[ℝ] ℝ) := fun j =>
      -((w.ofLp j) • (EuclideanSpace.proj i : E d →L[ℝ] ℝ) +
        (w.ofLp i) • (EuclideanSpace.proj j : E d →L[ℝ] ℝ))
    have hdΦ : HasFDerivAt
        (fun u : E d => ∑ j : Fin d, graphInvMetric d u i j * J u (EuclideanSpace.single j 1))
        (∑ j : Fin d,
          (graphInvMetric d w i j • dJu j + J w (EuclideanSpace.single j 1) • dgij j)) w := by
      rw [show (fun u : E d => ∑ j : Fin d, graphInvMetric d u i j * J u (EuclideanSpace.single j 1)) =
          ∑ j : Fin d, fun u : E d => graphInvMetric d u i j * J u (EuclideanSpace.single j 1) by
        ext u; simp]
      apply HasFDerivAt.sum
      intro j _
      have hgij : HasFDerivAt (fun u : E d => graphInvMetric d u i j) (dgij j) w := by
        have hmul_ij : HasFDerivAt (fun u : E d => u.ofLp i * u.ofLp j)
            ((w.ofLp j) • (EuclideanSpace.proj i : E d →L[ℝ] ℝ) +
              (w.ofLp i) • (EuclideanSpace.proj j : E d →L[ℝ] ℝ)) w := by
          refine (((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt).mul
            ((EuclideanSpace.proj j : E d →L[ℝ] ℝ).hasFDerivAt)).congr_fderiv ?_
          ext v; simp; ring
        have hconst : HasFDerivAt (fun _ : E d => (1 : Matrix (Fin d) (Fin d) ℝ) i j)
            (0 : E d →L[ℝ] ℝ) w :=
          hasFDerivAt_const (𝕜 := ℝ) _ w
        have hsub_ij := (hconst.sub hmul_ij).congr_fderiv (zero_sub _)
        exact hsub_ij.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          simp [graphInvMetric])
      have hJu : HasFDerivAt (fun u : E d => J u (EuclideanSpace.single j 1)) (dJu j) w := by
        simpa [dJu] using hdJ.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) w)
      refine (hgij.mul hJu).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
    have hev : (fun u : E d =>
        (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
          ∑ j : Fin d, graphInvMetric d u i j * J u (EuclideanSpace.single j 1)) =ᶠ[𝓝 w]
        (fun u : E d =>
          (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
            ∑ j : Fin d, graphInvMetric d u i j * fderiv ℝ h u (EuclideanSpace.single j 1)) := by
      filter_upwards [hje] with u hu
      simp_rw [hu]
    have hprod_d : HasFDerivAt
        (fun u : E d =>
          (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ *
            ∑ j : Fin d, graphInvMetric d u i j * fderiv ℝ h u (EuclideanSpace.single j 1))
        ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ •
            (∑ j : Fin d,
              (graphInvMetric d w i j • dJu j + J w (EuclideanSpace.single j 1) • dgij j)) +
          (∑ j : Fin d, graphInvMetric d w i j * J w (EuclideanSpace.single j 1)) •
            ((1 / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) • innerSL ℝ w)) w :=
      (hinv_sqrt.mul hdΦ).congr_of_eventuallyEq hev.symm
    rw [hprod_d.fderiv]
    simp only [add_apply, smul_apply,
      sum_apply, neg_apply, smul_eq_mul, dJu, dgij,
      ContinuousLinearMap.flip_apply]
    have hinner_ei : (innerSL ℝ w) (EuclideanSpace.single i 1) = w.ofLp i := by
      change ⟪w, EuclideanSpace.single i 1⟫_ℝ = w.ofLp i
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    have hproj : ∀ k : Fin d, (EuclideanSpace.proj k : E d →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
        (if k = i then (1 : ℝ) else 0) := by
      intro k
      change (EuclideanSpace.single i (1 : ℝ)).ofLp k = _
      simp [EuclideanSpace.single, eq_comm]
    have hJw : ∀ j : Fin d, J w (EuclideanSpace.single j 1) =
        fderiv ℝ h w (EuclideanSpace.single j 1) := by
      intro j; rw [hje.self_of_nhds]
    have hJ2 : ∀ j : Fin d,
        (fderiv ℝ J w (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 2 h w ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      intro j
      rw [iteratedFDeriv_two_apply, ← hje.fderiv_eq]
      rfl
    simp only [hinner_ei, hproj, ite_true, hJw, hJ2]
    rw [add_comm]
    congr 1
    · rw [mul_comm (∑ x : Fin d, _)]; ring
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  unfold chartLaplaceBeltrami coordLaplaceBeltramiFormula
  simp_rw [hterm]
  rw [Finset.mul_sum]
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hbasis : ∀ i : Fin d, (EuclideanSpace.basisFun (Fin d) ℝ) i = EuclideanSpace.single i 1 := by
    intro i; ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  let D1 : Fin d → ℝ := fun j => fderiv ℝ h w (EuclideanSpace.single j 1)
  let D2 : Fin d → Fin d → ℝ := fun i j =>
    iteratedFDeriv ℝ 2 h w ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have hrhs_lap : (∑ i : Fin d,
      iteratedFDeriv ℝ 2 h w
        ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i]) =
      ∑ i : Fin d, D2 i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbasis i]
  rw [hrhs_lap]
  change (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) *
      ((w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) *
        (∑ j : Fin d, graphInvMetric d w i j * D1 j) +
      (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
        (∑ j : Fin d, (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j +
          graphInvMetric d w i j * D2 i j)))) =
    (∑ i : Fin d, D2 i i) - (∑ i : Fin d, ∑ j : Fin d, w.ofLp i * w.ofLp j * D2 i j) -
      (d : ℝ) * ∑ j : Fin d, w.ofLp j * D1 j
  have hsplit_outer : (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) *
      ((w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) *
        (∑ j : Fin d, graphInvMetric d w i j * D1 j) +
      (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
        (∑ j : Fin d, (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j +
          graphInvMetric d w i j * D2 i j)))) =
      (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) *
        ((w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) *
          (∑ j : Fin d, graphInvMetric d w i j * D1 j))) +
      (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) * ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
        (∑ j : Fin d, (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j +
          graphInvMetric d w i j * D2 i j)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
  rw [hsplit_outer]
  have hsum_w2 : ∑ i : Fin d, w.ofLp i * w.ofLp i = ‖w‖ ^ 2 := by
    simpa [sq] using norm_sq_eq_sum_ofLp w
  let S1 := ∑ j : Fin d, w.ofLp j * D1 j
  have hinv_sum : ∀ i : Fin d,
      (∑ j : Fin d, graphInvMetric d w i j * D1 j) = D1 i - w.ofLp i * S1 := by
    intro i
    have hexp : ∀ j : Fin d,
        graphInvMetric d w i j * D1 j =
        (if j = i then D1 j else 0) - w.ofLp i * (w.ofLp j * D1 j) := by
      intro j
      simp only [graphInvMetric, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hji : j = i
      · subst hji; simp; ring
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [S1]
  have hpart1 : (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) *
      ((w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) *
        (∑ j : Fin d, graphInvMetric d w i j * D1 j))) = S1 := by
    simp_rw [hinv_sum]
    have hrew : ∀ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) *
        ((w.ofLp i / (Real.sqrt (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2))) * (D1 i - w.ofLp i * S1)) =
        (w.ofLp i * D1 i - (w.ofLp i * w.ofLp i) * S1) / (1 - ‖w‖ ^ 2) := by
      intro i; field_simp [hsq_pos.ne', h1.ne']
    simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w2]
    change (S1 - ‖w‖ ^ 2 * S1) / (1 - ‖w‖ ^ 2) = S1
    field_simp [h1.ne']
  have hpart2 : (∑ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) * ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
      ∑ j : Fin d, (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j +
        graphInvMetric d w i j * D2 i j))) =
      (∑ i : Fin d, D2 i i) - (∑ i : Fin d, ∑ j : Fin d, w.ofLp i * w.ofLp j * D2 i j) -
        ((d : ℝ) + 1) * S1 := by
    have hcancel : ∀ i : Fin d, Real.sqrt (1 - ‖w‖ ^ 2) * ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ *
        ∑ j : Fin d, (-(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j +
          graphInvMetric d w i j * D2 i j)) =
        (∑ j : Fin d, -(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j) +
        (∑ j : Fin d, graphInvMetric d w i j * D2 i j) := by
      intro i
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, Finset.sum_add_distrib]
    simp_rw [hcancel]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ i : Fin d, ∑ j : Fin d,
        -(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j) =
        -((d : ℝ) + 1) * S1 := by
      have hin : ∀ i : Fin d, (∑ j : Fin d,
          -(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j) =
          -S1 - w.ofLp i * D1 i := by
        intro i
        have hsp : ∀ j : Fin d,
            -(w.ofLp j + w.ofLp i * (if j = i then (1 : ℝ) else 0)) * D1 j =
            -(w.ofLp j * D1 j) - (if j = i then w.ofLp i * D1 j else 0) := by
          intro j; split_ifs <;> ring
        simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        simp [S1]
      simp_rw [hin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [S1]; ring
    have hsecond : (∑ i : Fin d, ∑ j : Fin d, graphInvMetric d w i j * D2 i j) =
        (∑ i : Fin d, D2 i i) - ∑ i : Fin d, ∑ j : Fin d, w.ofLp i * w.ofLp j * D2 i j := by
      have hin2 : ∀ i : Fin d, (∑ j : Fin d, graphInvMetric d w i j * D2 i j) =
          D2 i i - ∑ j : Fin d, w.ofLp i * w.ofLp j * D2 i j := by
        intro i
        have hexp : ∀ j : Fin d, graphInvMetric d w i j * D2 i j =
            (if j = i then D2 i j else 0) - w.ofLp i * w.ofLp j * D2 i j := by
          intro j
          simp only [graphInvMetric, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
          by_cases hji : j = i
          · subst hji; simp; ring
          · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
        simp_rw [hexp, Finset.sum_sub_distrib]
        simp
      simp_rw [hin2, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
    ring
  rw [hpart1, hpart2]
  dsimp [S1]
  ring

private theorem radialChartLift_line_second_deriv {d : ℕ} {h : E d → ℝ}
    {z : E (d + 1)} (hz : ‖z‖ = 1) (w : E d)
    (hw_eq : (CapCoordinates.split d z).2 = w) (hc : ContDiffAt ℝ 2 h w)
    (a : Fin (d + 1)) :
    let u_a : E d := (CapCoordinates.split d (EuclideanSpace.single a (1 : ℝ))).2
    let c : ℝ := z.ofLp a
    deriv (deriv (fun t : ℝ => radialChartLift d h (z + t • EuclideanSpace.single a (1 : ℝ)))) 0 =
      iteratedFDeriv ℝ 2 h w ![u_a - c • w, u_a - c • w] +
        fderiv ℝ h w ((3 * c ^ 2 - 1) • w - (2 * c) • u_a) := by
  intro u_a c
  let ea : E (d + 1) := EuclideanSpace.single a (1 : ℝ)
  let Qp : ℝ → ℝ := fun t => 1 + 2 * c * t + t ^ 2
  have hQp_0 : Qp 0 = 1 := by simp [Qp]
  have hQp_cont : Continuous Qp := by fun_prop
  have hQp_pos_nhds : ∀ᶠ t : ℝ in 𝓝 0, 0 < Qp t :=
    hQp_cont.continuousAt.eventually (lt_mem_nhds (by rw [hQp_0]; norm_num))
  have hnorm_line : ∀ t : ℝ, ‖z + t • ea‖ ^ 2 = Qp t := by
    intro t
    rw [norm_add_sq_real, hz, norm_smul, Real.norm_eq_abs,
      show ‖ea‖ = 1 by simp [ea, EuclideanSpace.single], mul_one, sq_abs,
      real_inner_smul_right,
      show ⟪z, ea⟫_ℝ = c by simp [ea, c, EuclideanSpace.inner_single_right]]
    dsimp [Qp]; ring
  let rf : ℝ → ℝ := fun t => (Real.sqrt (Qp t))⁻¹
  let rvel : ℝ → ℝ := fun t => -(c + t) * (Qp t) ^ (-(3 / 2 : ℝ))
  have hrf_0 : rf 0 = 1 := by simp [rf, Qp]
  have hrvel_0 : rvel 0 = -c := by simp [rvel, Qp]
  have hdQ_all : ∀ t : ℝ, HasDerivAt Qp (2 * c + 2 * t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * c * s) (2 * c) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h1.add h2
  have hrf_deriv : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt rf (rvel t) t := by
    filter_upwards [hQp_pos_nhds] with t ht
    have hsq_pos : 0 < Real.sqrt (Qp t) := Real.sqrt_pos.mpr ht
    have hds : HasDerivAt rf
        (-((2 * c + 2 * t) / (2 * Real.sqrt (Qp t))) / (Real.sqrt (Qp t)) ^ 2) t :=
      ((hdQ_all t).sqrt ht.ne').inv hsq_pos.ne'
    refine hds.congr_deriv ?_
    dsimp [rvel]
    have hrpow : (Qp t) ^ (-(3 / 2 : ℝ)) = 1 / (Real.sqrt (Qp t) * Qp t) := by
      rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by ring, Real.rpow_sub ht, Real.rpow_neg ht.le,
        ← Real.sqrt_eq_rpow, Real.rpow_one]
      field_simp [hsq_pos.ne', ht.ne']
    rw [hrpow, Real.sq_sqrt ht.le]
    field_simp [hsq_pos.ne', ht.ne']
  have hrvel_deriv : HasDerivAt rvel (3 * c ^ 2 - 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(c + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add c).neg
    have hQp0_ne : Qp 0 ≠ 0 := by rw [hQp_0]; norm_num
    have h2 : HasDerivAt (fun t : ℝ => (Qp t) ^ (-(3 / 2 : ℝ)))
        ((2 * c + 2 * 0) * (-(3 / 2 : ℝ)) * (Qp 0) ^ (-(3 / 2 : ℝ) - 1)) 0 := by
      have hr := (hdQ_all 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hQp0_ne)
      exact hr.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    rw [hQp_0]
    norm_num
    ring
  let γ_mod : ℝ → E d := fun t => rf t • (w + t • u_a)
  let γ_vel : ℝ → E d := fun t => rf t • u_a + rvel t • (w + t • u_a)
  have hγ_eq : (fun t : ℝ => radialChartLift d h (z + t • ea)) =ᶠ[𝓝 0]
      fun t => h (γ_mod t) := by
    filter_upwards [hQp_pos_nhds] with t ht
    unfold radialChartLift
    dsimp only [γ_mod, rf]
    congr 1
    have hn : ‖z + t • ea‖ = Real.sqrt (Qp t) := by
      rw [← hnorm_line t, Real.sqrt_sq (norm_nonneg _)]
    have ht_lin : (CapCoordinates.split d (z + t • ea)).2 = w + t • u_a := by
      rw [← hw_eq]; ext i; rfl
    rw [hn, ht_lin]
  rw [hγ_eq.deriv.deriv_eq]
  have hγ_0 : γ_mod 0 = w := by simp [γ_mod, hrf_0]
  have hvel_0 : γ_vel 0 = u_a - c • w := by
    dsimp only [γ_vel]
    rw [hrvel_0, hrf_0]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hγ_d : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt γ_mod (γ_vel t) t := by
    filter_upwards [hrf_deriv] with t hrt
    have hlin : HasDerivAt (fun s : ℝ => w + s • u_a) u_a t := by
      simpa using ((hasDerivAt_id t).smul_const u_a).const_add w
    exact hrt.smul hlin
  have hvel_d : HasDerivAt γ_vel ((3 * c ^ 2 - 1) • w - (2 * c) • u_a) 0 := by
    have hlin0 : HasDerivAt (fun s : ℝ => w + s • u_a) u_a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u_a).const_add w
    have hrf0 : HasDerivAt rf (-c) 0 := by rw [← hrvel_0]; exact hrf_deriv.self_of_nhds
    refine ((hrf0.smul_const u_a).add (hrvel_deriv.smul hlin0)).congr_deriv ?_
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrvel_0, zero_smul,
      add_zero]
    ring
  exact curve_second_deriv hc hγ_0 hvel_0 hγ_d hvel_d

/-- **Intrinsic Spherical Laplace–Beltrami Identity `(2.3b)`:**
For every `d : ℕ`, `w ∈ B_{ℝ^d}(0, 1)`, and `h : E d → ℝ` that is `C²` at `w`, the intrinsic
great-circle Laplace–Beltrami trace on `S^d` applied to `radialChartLift d h` at
`ξ = orthogonalGraph d w hw.le` equals `coordLaplaceBeltramiFormula d h w`. -/
theorem intrinsicLaplaceBeltrami_eq_formula {d : ℕ} {h : E d → ℝ} {w : E d}
    (hw : ‖w‖ < 1) (hc : ContDiffAt ℝ 2 h w) :
    let ξ := orthogonalGraph d w hw.le
    (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
        radialChartLift d h
          (SphereDimension.circle (ξ : E (d + 1))
            (SphericalHarmonics.radialFrame ξ j.succ) u))) 0) =
      coordLaplaceBeltramiFormula d h w := by
  intro ξ
  have hξ_norm : ‖(ξ : E (d + 1))‖ = 1 := ConeSurface.unit_norm ξ
  have hξ_ne : (ξ : E (d + 1)) ≠ 0 := by intro hz; simp [hz] at hξ_norm
  let tailCLM : E (d + 1) →L[ℝ] E d :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i : Fin d =>
        (EuclideanSpace.proj i.succ : E (d + 1) →L[ℝ] ℝ)))
  have htail_eq : ∀ z : E (d + 1), tailCLM z = (CapCoordinates.split d z).2 := by
    intro z; ext i; rfl
  let Ψ : E (d + 1) → E d := fun z => ‖z‖⁻¹ • tailCLM z
  have hΨ_eq : radialChartLift d h = h ∘ Ψ := by
    ext z; simp [radialChartLift, Ψ, htail_eq]
  have hΨ_ξ : Ψ (ξ : E (d + 1)) = w := by
    dsimp [Ψ, ξ, orthogonalGraph]
    rw [orthogonalGraphVec_norm hw.le, inv_one, one_smul, htail_eq, orthogonalGraphVec_split_snd]
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ (ξ : E (d + 1)) := by
    have hnorm_c2 : ContDiffAt ℝ 2 (fun z : E (d + 1) => ‖z‖) (ξ : E (d + 1)) :=
      contDiffAt_norm ℝ hξ_ne
    have hinv_c2 : ContDiffAt ℝ 2 (fun z : E (d + 1) => ‖z‖⁻¹) (ξ : E (d + 1)) :=
      hnorm_c2.inv (by rw [hξ_norm]; norm_num)
    exact hinv_c2.smul tailCLM.contDiff.contDiffAt
  have hH_c2 : ContDiffAt ℝ 2 (radialChartLift d h) (ξ : E (d + 1)) := by
    rw [hΨ_eq]
    exact ContDiffAt.comp (ξ : E (d + 1)) (hΨ_ξ.symm ▸ hc) hΨ_c2
  have hhom : ∀ r : ℝ, 0 < r → radialChartLift d h (r • (ξ : E (d + 1))) = h w := by
    intro r hr
    unfold radialChartLift
    have hsplit_smul : (CapCoordinates.split d (r • (ξ : E (d + 1)))).2 =
        r • (CapCoordinates.split d (ξ : E (d + 1))).2 := by ext i; rfl
    rw [norm_smul, Real.norm_of_nonneg hr.le, hξ_norm, mul_one, hsplit_smul, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
    exact congrArg h (orthogonalGraphVec_split_snd d w)
  have hrad_jet : fderiv ℝ (radialChartLift d h) (ξ : E (d + 1)) (ξ : E (d + 1)) = 0 ∧
      iteratedFDeriv ℝ 2 (radialChartLift d h) (ξ : E (d + 1))
        ![(ξ : E (d + 1)), (ξ : E (d + 1))] = 0 := by
    let ray : ℝ → E (d + 1) := fun t => (1 + t) • (ξ : E (d + 1))
    have hray_eq : (fun t : ℝ => radialChartLift d h (ray t)) =ᶠ[𝓝 0] fun _ => h w := by
      filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      exact hhom (1 + t) (by linarith)
    have hray_d : ∀ t : ℝ, HasDerivAt ray (ξ : E (d + 1)) t := fun t => by
      simpa [ray] using ((hasDerivAt_id t).const_add 1).smul_const (ξ : E (d + 1))
    have hray0 : ray 0 = (ξ : E (d + 1)) := by simp [ray]
    have hd1 : fderiv ℝ (radialChartLift d h) (ξ : E (d + 1)) (ξ : E (d + 1)) =
        deriv (fun t => radialChartLift d h (ray t)) 0 :=
      (((hH_c2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 (hray_d 0) hray0.symm).deriv).symm
    have hd2 := curve_second_deriv hH_c2 hray0 rfl (Eventually.of_forall hray_d)
      (hasDerivAt_const 0 (ξ : E (d + 1)))
    rw [hray_eq.deriv_eq, deriv_const] at hd1
    rw [hray_eq.deriv.deriv_eq] at hd2
    simp only [deriv_const', map_zero, add_zero] at hd2
    exact ⟨hd1, hd2.symm⟩
  have htrace_eq_lap : (∑ j : Fin d, deriv (deriv (fun u : ℝ =>
      radialChartLift d h
        (SphereDimension.circle (ξ : E (d + 1))
          (SphericalHarmonics.radialFrame ξ j.succ) u))) 0) =
      Δ (radialChartLift d h) (ξ : E (d + 1)) := by
    simp_rw [SphericalHarmonics.great_circle_hessian hH_c2, hrad_jet.1, sub_zero]
    simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (radialChartLift d h)
      (SphericalHarmonics.radialFrame ξ)]
    rw [Fin.sum_univ_succ, SphericalHarmonics.radialFrame_zero ξ, hrad_jet.2, zero_add]
  rw [htrace_eq_lap]
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (radialChartLift d h)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)]
  have hb_std : ∀ a : Fin (d + 1),
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) a = EuclideanSpace.single a 1 := by
    intro a; ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp_rw [hb_std]
  have hdir : ∀ a : Fin (d + 1),
      iteratedFDeriv ℝ 2 (radialChartLift d h) (ξ : E (d + 1))
        ![EuclideanSpace.single a 1, EuclideanSpace.single a 1] =
      iteratedFDeriv ℝ 2 h w
        ![(CapCoordinates.split d (EuclideanSpace.single a (1 : ℝ))).2 -
            ((ξ : E (d + 1)).ofLp a) • w,
          (CapCoordinates.split d (EuclideanSpace.single a (1 : ℝ))).2 -
            ((ξ : E (d + 1)).ofLp a) • w] +
      fderiv ℝ h w
        ((3 * ((ξ : E (d + 1)).ofLp a) ^ 2 - 1) • w -
          (2 * (ξ : E (d + 1)).ofLp a) •
            (CapCoordinates.split d (EuclideanSpace.single a (1 : ℝ))).2) := by
    intro a
    let ea := EuclideanSpace.single a (1 : ℝ)
    let line_a : ℝ → E (d + 1) := fun t => (ξ : E (d + 1)) + t • ea
    have hline_H : deriv (deriv (fun t : ℝ => radialChartLift d h (line_a t))) 0 =
        iteratedFDeriv ℝ 2 (radialChartLift d h) (ξ : E (d + 1)) ![ea, ea] := by
      have hd := curve_second_deriv (γ := line_a) (vel := fun _ => ea) hH_c2
        (by simp [line_a]) rfl
        (Eventually.of_forall fun t => by
          simpa [line_a] using ((hasDerivAt_id t).smul_const ea).const_add (ξ : E (d + 1)))
        (hasDerivAt_const 0 ea)
      simpa using hd
    rw [← hline_H]
    exact radialChartLift_line_second_deriv hξ_norm w (orthogonalGraphVec_split_snd d w) hc a
  simp_rw [hdir]
  rw [Fin.sum_univ_succ]
  have hξ_0 : (ξ : E (d + 1)).ofLp 0 = Real.sqrt (1 - ‖w‖ ^ 2) := rfl
  have hξ_succ : ∀ k : Fin d, (ξ : E (d + 1)).ofLp k.succ = w.ofLp k := fun _ => rfl
  have htail_0 : (CapCoordinates.split d (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ))).2 = 0 := by
    ext i; change (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)).ofLp i.succ = 0
    simp [EuclideanSpace.single]
  have htail_succ : ∀ k : Fin d,
      (CapCoordinates.split d (EuclideanSpace.single k.succ (1 : ℝ))).2 =
        EuclideanSpace.single k 1 := by
    intro k; ext i
    change (EuclideanSpace.single k.succ (1 : ℝ)).ofLp i.succ =
      (EuclideanSpace.single k (1 : ℝ)).ofLp i
    simp [EuclideanSpace.single]
  simp only [hξ_0, hξ_succ, htail_0, htail_succ, zero_sub, smul_zero, sub_zero]
  let B := iteratedFDeriv ℝ 2 h w
  let L := fderiv ℝ h w
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  have hsq_z0 : Real.sqrt (1 - ‖w‖ ^ 2) ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt h1.le
  have hB0 : B ![-(Real.sqrt (1 - ‖w‖ ^ 2) • w), -(Real.sqrt (1 - ‖w‖ ^ 2) • w)] =
      (1 - ‖w‖ ^ 2) * ∑ i : Fin d, ∑ j : Fin d,
        w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    rw [bilinear_expand_basis B (-(Real.sqrt (1 - ‖w‖ ^ 2) • w)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      -(Real.sqrt (1 - ‖w‖ ^ 2) * w.ofLp i) * -(Real.sqrt (1 - ‖w‖ ^ 2) * w.ofLp j) *
          B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        = (Real.sqrt (1 - ‖w‖ ^ 2) ^ 2) *
            (w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by ring
      _ = (1 - ‖w‖ ^ 2) *
            (w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by
          rw [hsq_z0]
  have hL0 : L ((3 * Real.sqrt (1 - ‖w‖ ^ 2) ^ 2 - 1) • w) =
      (2 - 3 * ‖w‖ ^ 2) * ∑ j : Fin d, w.ofLp j * L (EuclideanSpace.single j 1) := by
    rw [hsq_z0, show 3 * (1 - ‖w‖ ^ 2) - 1 = 2 - 3 * ‖w‖ ^ 2 by ring, L.map_smul, smul_eq_mul,
      linear_expand_basis L w]
  have hBk : ∀ k : Fin d,
      B ![EuclideanSpace.single k 1 - w.ofLp k • w, EuclideanSpace.single k 1 - w.ofLp k • w] =
      B ![EuclideanSpace.single k 1, EuclideanSpace.single k 1] -
        w.ofLp k * (∑ j : Fin d, w.ofLp j * B ![EuclideanSpace.single k 1, EuclideanSpace.single j 1]) -
        w.ofLp k * (∑ i : Fin d, w.ofLp i * B ![EuclideanSpace.single i 1, EuclideanSpace.single k 1]) +
        (w.ofLp k) ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
          w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    intro k
    rw [bilinear_expand_basis B (EuclideanSpace.single k 1 - w.ofLp k • w)]
    have hcoord : ∀ m : Fin d, (EuclideanSpace.single k (1 : ℝ) - w.ofLp k • w).ofLp m =
        (if m = k then (1 : ℝ) else 0) - w.ofLp k * w.ofLp m := by
      intro m
      simp [EuclideanSpace.single, eq_comm]
    simp_rw [hcoord]
    have hexp : ∀ i j : Fin d,
        ((if i = k then (1 : ℝ) else 0) - w.ofLp k * w.ofLp i) *
          ((if j = k then 1 else 0) - w.ofLp k * w.ofLp j) *
          B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        (if i = k then (if j = k then B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] else 0) else 0) -
          (if i = k then w.ofLp k * (w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) else 0) -
          (if j = k then w.ofLp k * (w.ofLp i * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) else 0) +
          (w.ofLp k) ^ 2 * (w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := by
      intro i j
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.mul_sum]
  have hLk : ∀ k : Fin d,
      L ((3 * (w.ofLp k) ^ 2 - 1) • w - (2 * w.ofLp k) • EuclideanSpace.single k 1) =
      (3 * (w.ofLp k) ^ 2 - 1) * (∑ j : Fin d, w.ofLp j * L (EuclideanSpace.single j 1)) -
        2 * (w.ofLp k * L (EuclideanSpace.single k 1)) := by
    intro k
    rw [map_sub, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, linear_expand_basis L w]
    ring
  change B ![-(Real.sqrt (1 - ‖w‖ ^ 2) • w), -(Real.sqrt (1 - ‖w‖ ^ 2) • w)] +
      L ((3 * Real.sqrt (1 - ‖w‖ ^ 2) ^ 2 - 1) • w) +
      ∑ k : Fin d,
        (B ![EuclideanSpace.single k 1 - w.ofLp k • w, EuclideanSpace.single k 1 - w.ofLp k • w] +
          L ((3 * (w.ofLp k) ^ 2 - 1) • w - (2 * w.ofLp k) • EuclideanSpace.single k 1)) =
    coordLaplaceBeltramiFormula d h w
  rw [hB0, hL0]
  simp_rw [hBk, hLk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    norm_sq_eq_sum_ofLp w]
  unfold coordLaplaceBeltramiFormula
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun (Fin d) ℝ)]
  have hb_d : ∀ i : Fin d, (EuclideanSpace.basisFun (Fin d) ℝ) i = EuclideanSpace.single i 1 := by
    intro i; ext r; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp_rw [hb_d]
  have hB_left : (∑ k : Fin d, w.ofLp k *
      ∑ j : Fin d, w.ofLp j * B ![EuclideanSpace.single k 1, EuclideanSpace.single j 1]) =
      ∑ i : Fin d, ∑ j : Fin d,
        w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hB_right : (∑ k : Fin d, w.ofLp k *
      ∑ i : Fin d, w.ofLp i * B ![EuclideanSpace.single i 1, EuclideanSpace.single k 1]) =
      ∑ i : Fin d, ∑ j : Fin d,
        w.ofLp i * w.ofLp j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    have h1' : (∑ k : Fin d, w.ofLp k *
        ∑ i : Fin d, w.ofLp i * B ![EuclideanSpace.single i 1, EuclideanSpace.single k 1]) =
        ∑ k : Fin d, ∑ i : Fin d,
          w.ofLp i * w.ofLp k * B ![EuclideanSpace.single i 1, EuclideanSpace.single k 1] := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1', Finset.sum_comm]
  have hL_sum : (∑ x : Fin d, (3 * (w.ofLp x) ^ 2 - 1)) = 3 * ‖w‖ ^ 2 - (d : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, norm_sq_eq_sum_ofLp w, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hB_left, hB_right, hL_sum, ← Finset.mul_sum]
  ring

/-! ## 3. Sharp `(1 + O(δ))` Surface-Measure Sandwich & Cap-to-Ball Geometry -/

/-- Northern-hemisphere slope cone `{p : ℝ × E d | 0 < p.1 ∧ p.1² + ‖p.2‖² < 1 ∧ p.1⁻¹ • p.2 ∈ U}`. -/
def slopeBallCone (d : ℕ) (U : Set (E d)) : Set (ℝ × E d) :=
  {p | 0 < p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ p.1⁻¹ • p.2 ∈ U}

/-- Truncated cone `{p : ℝ × E d | p.1 ∈ Ioo 0 b ∧ p.1⁻¹ • p.2 ∈ U}`. -/
def slopeTruncation (d : ℕ) (U : Set (E d)) (b : ℝ) : Set (ℝ × E d) :=
  {p | p.1 ∈ Ioo 0 b ∧ p.1⁻¹ • p.2 ∈ U}

/-- Northern-hemisphere direction set `{η ∈ S^d | 0 < η₀ ∧ η₀⁻¹ • η_tail ∈ U}`. -/
def slopeDirections (d : ℕ) (U : Set (E d)) : Set (sphere (0 : E (d + 1)) 1) :=
  {η | 0 < (CapCoordinates.split d (η : E (d + 1))).1 ∧
    ((CapCoordinates.split d (η : E (d + 1))).1)⁻¹ •
      (CapCoordinates.split d (η : E (d + 1))).2 ∈ U}

/-- Graph patch `{η ∈ S^d | 0 < η₀ ∧ η_tail ∈ A}`. -/
def graphPatchSet (d : ℕ) (A : Set (E d)) : Set (sphere (0 : E (d + 1)) 1) :=
  {η | 0 < (CapCoordinates.split d (η : E (d + 1))).1 ∧
    (CapCoordinates.split d (η : E (d + 1))).2 ∈ A}

/-- Forward slope map `w ↦ (√(1 - ‖w‖²))⁻¹ • w` and inverse slope map `u ↦ (√(1 + ‖u‖²))⁻¹ • u`. -/
def graphSlope (d : ℕ) (w : E d) : E d :=
  (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ • w

def slopeInv (d : ℕ) (u : E d) : E d :=
  (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • u

theorem slopeInv_graphSlope {d : ℕ} {w : E d} (hw : ‖w‖ < 1) :
    slopeInv d (graphSlope d w) = w := by
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
    linarith
  have hsq : 0 < Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr h1
  unfold slopeInv graphSlope
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq.le), mul_pow, inv_pow, Real.sq_sqrt h1.le]
  have hid : 1 + (1 - ‖w‖ ^ 2)⁻¹ * ‖w‖ ^ 2 = ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt h1.le]
    field_simp [h1.ne']
    ring
  rw [hid, Real.sqrt_sq (inv_nonneg.mpr hsq.le), inv_inv, smul_smul, mul_inv_cancel₀ hsq.ne',
    one_smul]

theorem slopeInv_lipschitz (d : ℕ) : LipschitzWith 1 (slopeInv d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  let ax : E (d + 1) := WithLp.toLp 2 (Fin.cases 1 (fun i => x.ofLp i))
  let ay : E (d + 1) := WithLp.toLp 2 (Fin.cases 1 (fun i => y.ofLp i))
  have hax_sq : ‖ax‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
    rw [CapCoordinates.split_norm]; change (1 : ℝ) ^ 2 + ‖x‖ ^ 2 = _; ring
  have hay_sq : ‖ay‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
    rw [CapCoordinates.split_norm]; change (1 : ℝ) ^ 2 + ‖y‖ ^ 2 = _; ring
  have hax_norm : ‖ax‖ = Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [← hax_sq, Real.sqrt_sq (norm_nonneg ax)]
  have hay_norm : ‖ay‖ = Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [← hay_sq, Real.sqrt_sq (norm_nonneg ay)]
  have hax_ge1 : 1 ≤ ‖ax‖ := by nlinarith [hax_sq, sq_nonneg ‖x‖, norm_nonneg ax]
  have hay_ge1 : 1 ≤ ‖ay‖ := by nlinarith [hay_sq, sq_nonneg ‖y‖, norm_nonneg ay]
  have hax_pos : 0 < ‖ax‖ := lt_of_lt_of_le zero_lt_one hax_ge1
  have hay_pos : 0 < ‖ay‖ := lt_of_lt_of_le zero_lt_one hay_ge1
  let px : E (d + 1) := ‖ax‖⁻¹ • ax
  let py : E (d + 1) := ‖ay‖⁻¹ • ay
  have hpx_norm : ‖px‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hax_pos.le), inv_mul_cancel₀ hax_pos.ne']
  have hpy_norm : ‖py‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hay_pos.le), inv_mul_cancel₀ hay_pos.ne']
  have htail_le : ‖slopeInv d x - slopeInv d y‖ ^ 2 ≤ ‖px - py‖ ^ 2 := by
    have hsplit := CapCoordinates.split_norm (px - py)
    have h2 : (CapCoordinates.split d (px - py)).2 = slopeInv d x - slopeInv d y := by
      ext i
      change ‖ax‖⁻¹ * x.ofLp i - ‖ay‖⁻¹ * y.ofLp i =
        (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * x.ofLp i - (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y.ofLp i
      rw [hax_norm, hay_norm]
    rw [h2] at hsplit
    nlinarith [sq_nonneg (CapCoordinates.split d (px - py)).1]
  have hunit_le : ‖px - py‖ ^ 2 ≤ ‖ax - ay‖ ^ 2 := by
    have hp := norm_sub_sq_real px py
    rw [hpx_norm, hpy_norm] at hp
    have ha := norm_sub_sq_real ax ay
    have hip : ⟪px, py⟫_ℝ * (‖ax‖ * ‖ay‖) = ⟪ax, ay⟫_ℝ := by
      dsimp [px, py]
      rw [real_inner_smul_left, real_inner_smul_right]
      field_simp [hax_pos.ne', hay_pos.ne']
    have hprod_ge1 : 1 ≤ ‖ax‖ * ‖ay‖ := one_le_mul_of_one_le_of_one_le hax_ge1 hay_ge1
    nlinarith [sq_nonneg (‖ax‖ - ‖ay‖), sq_nonneg ‖px - py‖]
  have hdiff_eq : ‖ax - ay‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [CapCoordinates.split_norm]
    have h1 : (CapCoordinates.split d (ax - ay)).1 = 0 := by change (1 : ℝ) - 1 = 0; ring
    have h2 : (CapCoordinates.split d (ax - ay)).2 = x - y := by ext i; rfl
    rw [h1, h2]; ring
  have htot : ‖slopeInv d x - slopeInv d y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp htot

theorem graph_height_lipschitz {d : ℕ} {x y : E d} {δ : ℝ}
    (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    |Real.sqrt (1 - ‖x‖ ^ 2) - Real.sqrt (1 - ‖y‖ ^ 2)| ≤ 2 * δ * ‖x - y‖ := by
  let a := Real.sqrt (1 - ‖x‖ ^ 2)
  let b := Real.sqrt (1 - ‖y‖ ^ 2)
  have hx1 : ‖x‖ ≤ 1 / 2 := hx.trans hδ
  have hy1 : ‖y‖ ≤ 1 / 2 := hy.trans hδ
  have ha2 : a ^ 2 = 1 - ‖x‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx1 2])
  have hb2 : b ^ 2 = 1 - ‖y‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy1 2])
  have ha_lo : 1 / 2 ≤ a :=
    Real.le_sqrt_of_sq_le (by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx1 2])
  have hb_lo : 1 / 2 ≤ b :=
    Real.le_sqrt_of_sq_le (by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy1 2])
  have hab : 1 ≤ a + b := by linarith
  have heq : |a - b| * (a + b) = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
    have hp : (a - b) * (a + b) = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by nlinarith [ha2, hb2]
    have habs := congrArg abs hp
    rwa [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at habs
  have hrev : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := abs_le.mpr
    ⟨by linarith [norm_sub_norm_le x y],
     by simpa [norm_sub_rev y x] using norm_sub_norm_le y x⟩
  calc
    |a - b| ≤ |a - b| * (a + b) := le_mul_of_one_le_right (abs_nonneg _) hab
    _ = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := heq
    _ ≤ ‖x - y‖ * (2 * δ) :=
      mul_le_mul hrev (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = 2 * δ * ‖x - y‖ := mul_comm _ _

theorem graphSlope_lipschitzOn {d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    LipschitzOnWith ⟨1 + 4 * δ, by positivity⟩ (graphSlope d) (closedBall (0 : E d) δ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [mem_closedBall_zero_iff] at hx hy
  change ‖graphSlope d x - graphSlope d y‖ ≤ (1 + 4 * δ) * ‖x - y‖
  let a := Real.sqrt (1 - ‖x‖ ^ 2)
  let b := Real.sqrt (1 - ‖y‖ ^ 2)
  have ha_lo : 1 - δ ≤ a := Real.le_sqrt_of_sq_le
    (by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, hδ])
  have hb_lo : 1 - δ ≤ b := Real.le_sqrt_of_sq_le
    (by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2, hδ])
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hia : a⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ ha_pos]
    nlinarith [mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ 1 + 2 * δ)]
  have hab : 1 / 2 ≤ a * b := by
    have h1 : 3 / 4 ≤ a := by linarith
    have h2 : 3 / 4 ≤ b := by linarith
    nlinarith
  have hmod : |a⁻¹ - b⁻¹| ≤ 4 * δ * ‖x - y‖ := by
    rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp, abs_div, abs_of_pos (mul_pos ha_pos hb_pos),
      abs_sub_comm b a, div_le_iff₀ (mul_pos ha_pos hb_pos)]
    have hlip := graph_height_lipschitz hδ0 (by linarith : δ ≤ 1 / 2) hx hy
    change |a - b| ≤ 2 * δ * ‖x - y‖ at hlip
    nlinarith [mul_nonneg hδ0 (norm_nonneg (x - y))]
  have hdecomp : graphSlope d x - graphSlope d y = a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by
    unfold graphSlope
    rw [smul_sub, sub_smul]
    dsimp [a, b]; abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
  have hj := mul_le_mul_of_nonneg_right hia (norm_nonneg (x - y))
  have hk := mul_le_mul hmod hy (norm_nonneg y) (by positivity)
  have hl : (4 * δ * ‖x - y‖) * δ ≤ 2 * δ * ‖x - y‖ := by
    nlinarith [mul_nonneg hδ0 (norm_nonneg (x - y)), hδ]
  linarith

theorem lipschitz_volume_image_ed {d : ℕ} {f : E d → E d} {A : Set (E d)} {K : ℝ≥0}
    (hf : LipschitzOnWith K f A) :
    volume (f '' A) ≤ (K : ℝ≥0∞) ^ d * volume A := by
  have hmass := hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ (d : ℝ) by positivity)
  rw [ENNReal.rpow_natCast] at hmass
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def,
    finrank_euclideanSpace, Fintype.card_fin]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass zero_le
    _ = _ := by ac_rfl

theorem graphPatchSet_eq_slopeDirections {d : ℕ} {A : Set (E d)} {δ : ℝ}
    (hδ : δ < 1) (hA : A ⊆ closedBall (0 : E d) δ) :
    graphPatchSet d A = slopeDirections d (graphSlope d '' A) := by
  ext η
  constructor
  · rintro ⟨hη0, hwA⟩
    let w := (CapCoordinates.split d (η : E (d + 1))).2
    have hw_lt1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp (hA hwA)).trans_lt hδ
    have hnorm_sq : (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 + ‖w‖ ^ 2 = 1 := by
      rw [← CapCoordinates.split_norm, ConeSurface.unit_norm]; ring
    have hη0_eq : (CapCoordinates.split d (η : E (d + 1))).1 = Real.sqrt (1 - ‖w‖ ^ 2) := by
      have : (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 = 1 - ‖w‖ ^ 2 := by linarith
      rw [← this, Real.sqrt_sq hη0.le]
    refine ⟨hη0, w, hwA, ?_⟩
    rw [hη0_eq]; rfl
  · rintro ⟨hη0, w, hwA, hslope⟩
    let s := (CapCoordinates.split d (η : E (d + 1))).1
    let v := (CapCoordinates.split d (η : E (d + 1))).2
    have hw_lt1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp (hA hwA)).trans_lt hδ
    have hinv_eq := congrArg (slopeInv d) hslope
    rw [slopeInv_graphSlope hw_lt1] at hinv_eq
    have hnorm_sq : s ^ 2 + ‖v‖ ^ 2 = 1 := by
      rw [← CapCoordinates.split_norm, ConeSurface.unit_norm]; ring
    have hsl_v : slopeInv d (s⁻¹ • v) = v := by
      unfold slopeInv
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη0.le), mul_pow, inv_pow]
      have hid : 1 + (s ^ 2)⁻¹ * ‖v‖ ^ 2 = (s⁻¹) ^ 2 := by
        have hs_ne : s ≠ 0 := hη0.ne'
        rw [inv_pow]
        field_simp [hs_ne]
        linarith [hnorm_sq]
      rw [hid, Real.sqrt_sq (inv_nonneg.mpr hη0.le), inv_inv, smul_smul,
        mul_inv_cancel₀ hη0.ne', one_smul]
    change w = slopeInv d (s⁻¹ • v) at hinv_eq
    rw [hsl_v] at hinv_eq
    refine ⟨hη0, ?_⟩
    change v ∈ A
    rwa [← hinv_eq]

theorem slopeDirections_measure_sandwich {d : ℕ} (hd : 1 ≤ d) {U : Set (E d)}
    (hU_meas : MeasurableSet U) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hU_sub : U ⊆ closedBall (0 : E d) (2 * δ)) :
    let σ := (volume : Measure (E (d + 1))).toSphere
    ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) * volume U ≤ σ (slopeDirections d U) ∧
      σ (slopeDirections d U) ≤ volume U := by
  intro σ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfst_cont : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
      (CapCoordinates.split d (η : E (d + 1))).1) := by
    have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).1) =
        fun η : sphere (0 : E (d + 1)) 1 => (η : E (d + 1)).ofLp 0 := rfl
    rw [heq]
    exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hsnd_cont : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
      (CapCoordinates.split d (η : E (d + 1))).2) := by
    have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).2) =
        fun η : sphere (0 : E (d + 1)) 1 =>
          WithLp.toLp 2 (fun i : Fin d => (η : E (d + 1)).ofLp i.succ) := by ext η i; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i =>
        ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
  have hSD_meas : MeasurableSet (slopeDirections d U) := by
    change MeasurableSet ({η : sphere (0 : E (d + 1)) 1 |
        (0 : ℝ) < (CapCoordinates.split d (η : E (d + 1))).1} ∩
      (fun η : sphere (0 : E (d + 1)) 1 =>
        ((CapCoordinates.split d (η : E (d + 1))).1)⁻¹ •
          (CapCoordinates.split d (η : E (d + 1))).2) ⁻¹' U)
    exact (measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ))
      hfst_cont.measurable).inter
      (hU_meas.preimage (hfst_cont.measurable.inv.smul hsnd_cont.measurable))
  have hCone_meas : MeasurableSet (slopeBallCone d U) := by
    change MeasurableSet ({p : ℝ × E d | (0 : ℝ) < p.1} ∩
      ({p : ℝ × E d | p.1 ^ 2 + ‖p.2‖ ^ 2 < (1 : ℝ)} ∩
        (fun p : ℝ × E d => p.1⁻¹ • p.2) ⁻¹' U))
    exact (measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ)) measurable_fst).inter
      ((measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.norm.pow_const 2))
        (measurable_const : Measurable fun _ => (1 : ℝ))).inter
        (hU_meas.preimage (measurable_fst.inv.smul measurable_snd)))
  have hcone_eq : Ioo (0 : ℝ) 1 • (Subtype.val '' slopeDirections d U) =
      (CapCoordinates.split d) ⁻¹' (slopeBallCone d U) := by
    ext z
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, w, ⟨η, ⟨hη0, hηU⟩, rfl⟩, rfl⟩
      have hs : (CapCoordinates.split d (r • (η : E (d + 1)))).1 =
          r * (CapCoordinates.split d (η : E (d + 1))).1 := rfl
      have hv : (CapCoordinates.split d (r • (η : E (d + 1)))).2 =
          r • (CapCoordinates.split d (η : E (d + 1))).2 := by ext i; rfl
      have hn : (CapCoordinates.split d (r • (η : E (d + 1)))).1 ^ 2 +
          ‖(CapCoordinates.split d (r • (η : E (d + 1)))).2‖ ^ 2 = r ^ 2 := by
        rw [← CapCoordinates.split_norm, norm_smul, ConeSurface.unit_norm,
          Real.norm_of_nonneg hr0.le, mul_one]
      refine ⟨by rw [hs]; positivity, by rw [hn]; nlinarith, ?_⟩
      rw [hs, hv, mul_inv, smul_smul]
      have : r⁻¹ * (CapCoordinates.split d (η : E (d + 1))).1⁻¹ * r =
          (CapCoordinates.split d (η : E (d + 1))).1⁻¹ := by field_simp [hr0.ne']
      rwa [this]
    · rintro ⟨hs0, hlt1, hU_mem⟩
      have hnorm_sq := CapCoordinates.split_norm z
      have hpos : 0 < ‖z‖ :=
        Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖(CapCoordinates.split d z).2‖]) |>.trans_eq
          (Real.sqrt_sq (norm_nonneg z))
      have hlt : ‖z‖ < 1 := by nlinarith [norm_nonneg z]
      let η : sphere (0 : E (d + 1)) 1 := ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
      have hs_η : (CapCoordinates.split d (η : E (d + 1))).1 = ‖z‖⁻¹ * (CapCoordinates.split d z).1 := rfl
      have hv_η : (CapCoordinates.split d (η : E (d + 1))).2 = ‖z‖⁻¹ • (CapCoordinates.split d z).2 := by
        ext i; rfl
      refine ⟨‖z‖, ⟨hpos, hlt⟩, (η : E (d + 1)), ⟨η, ⟨by rw [hs_η]; positivity, ?_⟩, rfl⟩, ?_⟩
      · rw [hs_η, hv_η, mul_inv, inv_inv, smul_smul]
        have : ‖z‖ * ((CapCoordinates.split d z).1)⁻¹ * ‖z‖⁻¹ = ((CapCoordinates.split d z).1)⁻¹ := by
          field_simp [hpos.ne']
        rwa [this]
      · change ‖z‖ • (‖z‖⁻¹ • z) = z
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [Measure.toSphere_apply' _ hSD_meas, finrank_euclideanSpace, Fintype.card_fin, hcone_eq,
    (CapCoordinates.split_measure d).measure_preimage hCone_meas.nullMeasurableSet]
  let μ : Measure (ℝ × E d) := (volume : Measure ℝ).prod (volume : Measure (E d))
  change _ ≤ ((d + 1 : ℕ) : ℝ≥0∞) * μ (slopeBallCone d U) ∧
    ((d + 1 : ℕ) : ℝ≥0∞) * μ (slopeBallCone d U) ≤ _
  have htrunc_vol : ∀ r : ℝ, 0 ≤ r →
      ((d + 1 : ℕ) : ℝ≥0∞) * μ (slopeTruncation d U r) =
        ENNReal.ofReal (r ^ (d + 1)) * volume U := by
    intro r hr
    have htr_meas : MeasurableSet (slopeTruncation d U r) :=
      (measurable_fst measurableSet_Ioo).inter
        (hU_meas.preimage (measurable_fst.inv.smul measurable_snd))
    have hslice : (fun s : ℝ => volume (Prod.mk s ⁻¹' slopeTruncation d U r)) =
        (Ioo 0 r).indicator (fun s => ENNReal.ofReal (s ^ d) * volume U) := by
      ext s
      by_cases hs : s ∈ Ioo 0 r
      · have hpre : Prod.mk s ⁻¹' slopeTruncation d U r = s • U := by
          ext v; constructor
          · rintro ⟨_, hv⟩; exact ⟨s⁻¹ • v, hv, smul_inv_smul₀ hs.1.ne' v⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨hs, by simpa [inv_smul_smul₀ hs.1.ne'] using hu⟩
        rw [hpre, Measure.addHaar_smul_of_nonneg volume hs.1.le, finrank_euclideanSpace,
          Fintype.card_fin, indicator_of_mem hs]
      · have hemp : Prod.mk s ⁻¹' slopeTruncation d U r = ∅ := by
          ext v; simp only [mem_preimage, slopeTruncation, mem_empty_iff_false, iff_false]
          exact fun h => hs h.1
        rw [hemp, measure_empty, indicator_of_notMem hs]
    rw [Measure.prod_apply htr_meas, hslice, lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ d)),
      restrict_Ioo_eq_restrict_Ioc, ← mul_assoc]
    congr 1
    have hc_pow : Continuous (fun s : ℝ => s ^ d) := by fun_prop
    have hnn_pow : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) r)] fun s : ℝ => s ^ d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using pow_nonneg hs.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal (hc_pow.intervalIntegrable 0 r).1 hnn_pow,
      ← intervalIntegral.integral_of_le hr, integral_pow, zero_pow (by omega), sub_zero]
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [show ((d + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
        Nat.cast_add, Nat.cast_one],
      ← ENNReal.ofReal_mul hd1_pos.le]
    congr 1
    field_simp [hd1_pos.ne']
  let b := 1 - 2 * δ
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hsub_lo : slopeTruncation d U b ⊆ slopeBallCone d U := by
    rintro ⟨s, v⟩ ⟨⟨hs0, hsb⟩, hvU⟩
    change 0 < s at hs0
    change s < b at hsb
    change s⁻¹ • v ∈ U at hvU
    have hnorm_le : ‖s⁻¹ • v‖ ≤ 2 * δ := mem_closedBall_zero_iff.mp (hU_sub hvU)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0), inv_mul_eq_div,
      div_le_iff₀ hs0] at hnorm_le
    have hv2 : ‖v‖ ^ 2 ≤ 4 * δ ^ 2 * s ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) hnorm_le 2
      linarith
    have hs2 : s ^ 2 < b ^ 2 := pow_lt_pow_left₀ hsb hs0.le (by norm_num)
    have hb_cut : b ^ 2 * (1 + 4 * δ ^ 2) ≤ 1 := by
      dsimp [b]
      have h1 : 0 ≤ 1 - 2 * δ := by linarith
      have h2 : 0 ≤ 1 - δ := by linarith
      have hprod_nn : 0 ≤ 4 * δ * ((1 - 2 * δ) + 4 * δ ^ 2 * (1 - δ)) := by positivity
      linarith [show 1 - (1 - 2 * δ) ^ 2 * (1 + 4 * δ ^ 2) =
        4 * δ * ((1 - 2 * δ) + 4 * δ ^ 2 * (1 - δ)) by ring]
    have hlt_prod : s ^ 2 * (1 + 4 * δ ^ 2) < b ^ 2 * (1 + 4 * δ ^ 2) :=
      mul_lt_mul_of_pos_right hs2 (by positivity)
    exact ⟨hs0, by change s ^ 2 + ‖v‖ ^ 2 < 1; linarith, hvU⟩
  have hsub_hi : slopeBallCone d U ⊆ slopeTruncation d U 1 := by
    rintro ⟨s, v⟩ ⟨hs0, hlt1, hvU⟩
    exact ⟨⟨hs0, by nlinarith [sq_nonneg ‖v‖, sq_nonneg (s - 1)]⟩, hvU⟩
  constructor
  · rw [← htrunc_vol b hb0]
    exact mul_le_mul_of_nonneg_left (measure_mono hsub_lo) zero_le
  · calc
      ((d + 1 : ℕ) : ℝ≥0∞) * μ (slopeBallCone d U)
        ≤ ((d + 1 : ℕ) : ℝ≥0∞) * μ (slopeTruncation d U 1) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_hi) zero_le
      _ = volume U := by rw [htrunc_vol 1 zero_le_one, one_pow, ENNReal.ofReal_one, one_mul]

/-- **Sharp `(1 + O(δ))` Orthogonal-Graph Surface-Measure Sandwich:**
For every `d ≥ 1`, `0 ≤ δ ≤ 1 / 4`, and measurable `A ⊆ closedBall (0 : E d) δ`,
`(1 - 2 δ)^{d + 1} vol(A) ≤ σ(graphPatchSet d A) ≤ (1 + 4 δ)^d vol(A)`. -/
theorem orthogonal_graph_measure_sandwich {d : ℕ} (hd : 1 ≤ d) {A : Set (E d)}
    (hA_meas : MeasurableSet A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hA_sub : A ⊆ closedBall (0 : E d) δ) :
    let σ := (volume : Measure (E (d + 1))).toSphere
    ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) * volume A ≤ σ (graphPatchSet d A) ∧
      σ (graphPatchSet d A) ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * volume A := by
  intro σ
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let U := graphSlope d '' A
  have hlip_fwd := (graphSlope_lipschitzOn hδ0 hδ).mono hA_sub
  have hinj : InjOn (graphSlope d) A := by
    intro x hx y hy heq
    have hx1 : ‖x‖ < 1 := (mem_closedBall_zero_iff.mp (hA_sub hx)).trans_lt (by linarith)
    have hy1 : ‖y‖ < 1 := (mem_closedBall_zero_iff.mp (hA_sub hy)).trans_lt (by linarith)
    calc
      x = slopeInv d (graphSlope d x) := (slopeInv_graphSlope hx1).symm
      _ = slopeInv d (graphSlope d y) := congrArg (slopeInv d) heq
      _ = y := slopeInv_graphSlope hy1
  have hU_meas : MeasurableSet U :=
    hA_meas.image_of_continuousOn_injOn hlip_fwd.continuousOn hinj
  have hU_sub : U ⊆ closedBall (0 : E d) (2 * δ) := by
    rintro _ ⟨w, hwA, rfl⟩
    have hw_le : ‖w‖ ≤ δ := mem_closedBall_zero_iff.mp (hA_sub hwA)
    have hsq_lo : 1 / 2 ≤ Real.sqrt (1 - ‖w‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw_le 2, hδ])
    have hinv_le : (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    rw [mem_closedBall_zero_iff, graphSlope, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul hinv_le hw_le (norm_nonneg w) (by norm_num)).trans_eq (by ring)
  obtain ⟨hlo_cone, hhi_cone⟩ := slopeDirections_measure_sandwich hd hU_meas hδ0 hδ hU_sub
  rw [graphPatchSet_eq_slopeDirections (by linarith : δ < 1) hA_sub]
  have hinv_img : slopeInv d '' U = A := by
    ext w; constructor
    · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
      have hx1 : ‖x‖ < 1 := (mem_closedBall_zero_iff.mp (hA_sub hxA)).trans_lt (by linarith)
      rwa [slopeInv_graphSlope hx1]
    · intro hwA
      have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp (hA_sub hwA)).trans_lt (by linarith)
      exact ⟨graphSlope d w, ⟨w, hwA, rfl⟩, slopeInv_graphSlope hw1⟩
  have hvol_lo : volume A ≤ volume U := by
    have h1 := lipschitz_volume_image_ed ((slopeInv_lipschitz d).lipschitzOnWith (s := U))
    simpa [hinv_img] using h1
  have hvol_hi : volume U ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * volume A := by
    have h1 := lipschitz_volume_image_ed hlip_fwd
    have hcoe : (ENNReal.ofNNReal ⟨1 + 4 * δ, by positivity⟩) ^ d =
        ENNReal.ofReal ((1 + 4 * δ) ^ d) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      rfl
    exact h1.trans_eq (congrArg (· * volume A) hcoe)
  exact ⟨(mul_le_mul_of_nonneg_left hvol_lo zero_le).trans hlo_cone,
    hhi_cone.trans hvol_hi⟩

/-- Chordal distortion of `orthogonalGraphVec d` on `closedBall 0 δ` (`0 ≤ δ ≤ 1 / 2`). -/
theorem orthogonalGraphVec_chord {d : ℕ} {u w : E d} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hu : ‖u‖ ≤ δ) (hw : ‖w‖ ≤ δ) :
    ‖u - w‖ ≤ ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ∧
      ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ≤ (1 + 2 * δ) * ‖u - w‖ := by
  have hsq := CapCoordinates.split_norm (orthogonalGraphVec d u - orthogonalGraphVec d w)
  have h1 : (CapCoordinates.split d (orthogonalGraphVec d u - orthogonalGraphVec d w)).1 =
      Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2) := rfl
  have h2 : (CapCoordinates.split d (orthogonalGraphVec d u - orthogonalGraphVec d w)).2 = u - w := by
    ext i; rfl
  rw [h1, h2] at hsq
  constructor
  · have hle : ‖u - w‖ ^ 2 ≤ ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2))]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  · have htri : ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ≤
        |Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2)| + ‖u - w‖ := by
      have habs : (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 =
          |Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2)| ^ 2 := (sq_abs _).symm
      have hsq_le : ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ^ 2 ≤
          (|Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2)| + ‖u - w‖) ^ 2 := by
        nlinarith [habs,
          mul_nonneg (abs_nonneg (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sqrt (1 - ‖w‖ ^ 2)))
            (norm_nonneg (u - w))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    linarith [graph_height_lipschitz hδ0 hδ hu hw]

/-- Closed-cap enclosure in `graphPatchSet` for `‖w‖ ≤ δ / 2`, `0 ≤ δ ≤ 1 / 4`, `0 < t ≤ δ / 4`. -/
theorem closedCap_subset_graphPatchSet {d : ℕ} {w : E d} {δ t : ℝ}
    (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hw : ‖w‖ ≤ δ / 2)
    (ht0 : 0 < t) (ht : t ≤ δ / 4) :
    let hw1 : ‖w‖ ≤ 1 := by linarith
    ClosedCaps.closed (orthogonalGraph d w hw1) ((1 + 2 * δ) * t) ⊆
      graphPatchSet d (closedBall w ((1 + 2 * δ) * t)) := by
  intro hw1 η hη
  change ‖(η : E (d + 1)) - orthogonalGraphVec d w‖ ≤ (1 + 2 * δ) * t at hη
  have hsplit := CapCoordinates.split_norm ((η : E (d + 1)) - orthogonalGraphVec d w)
  have hf : (CapCoordinates.split d ((η : E (d + 1)) - orthogonalGraphVec d w)).1 =
      (CapCoordinates.split d (η : E (d + 1))).1 - Real.sqrt (1 - ‖w‖ ^ 2) := rfl
  have hs : (CapCoordinates.split d ((η : E (d + 1)) - orthogonalGraphVec d w)).2 =
      (CapCoordinates.split d (η : E (d + 1))).2 - w := by ext i; rfl
  rw [hf, hs] at hsplit
  have ht'_le : (1 + 2 * δ) * t ≤ 3 * δ / 8 := by nlinarith
  have hw_sq : 1 / 2 ≤ Real.sqrt (1 - ‖w‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2, hδ])
  have hfst_diff : |(CapCoordinates.split d (η : E (d + 1))).1 - Real.sqrt (1 - ‖w‖ ^ 2)| ≤
      (1 + 2 * δ) * t := by
    have h1 : ((CapCoordinates.split d (η : E (d + 1))).1 - Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 ≤
        ((1 + 2 * δ) * t) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hη 2
      nlinarith [sq_nonneg ‖(CapCoordinates.split d (η : E (d + 1))).2 - w‖]
    rw [← sq_abs] at h1
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp h1
  have hsnd_diff : ‖(CapCoordinates.split d (η : E (d + 1))).2 - w‖ ≤ (1 + 2 * δ) * t := by
    have h1 : ‖(CapCoordinates.split d (η : E (d + 1))).2 - w‖ ^ 2 ≤ ((1 + 2 * δ) * t) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hη 2
      nlinarith [sq_nonneg ((CapCoordinates.split d (η : E (d + 1))).1 - Real.sqrt (1 - ‖w‖ ^ 2))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  refine ⟨?_, ?_⟩
  · rw [abs_le] at hfst_diff
    linarith
  · rwa [mem_closedBall, dist_eq_norm]

/-- Disintegration sandwich for `lintegral` of a chart-lifted nonnegative function on `S^d`. -/
theorem graphPatch_lintegral_sandwich {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (g : E d → ℝ≥0∞) (hg : Measurable g) :
    let σ := (volume : Measure (E (d + 1))).toSphere
    let P := graphPatchSet d (closedBall (0 : E d) δ)
    let liftG : sphere (0 : E (d + 1)) 1 → ℝ≥0∞ :=
      P.indicator (fun η => g (CapCoordinates.split d (η : E (d + 1))).2)
    Measurable liftG ∧
      (∫⁻ η, liftG η ∂σ ≤
        ENNReal.ofReal ((1 + 4 * δ) ^ d) * ∫⁻ w in closedBall (0 : E d) δ, g w) ∧
      (∀ S : Set (sphere (0 : E (d + 1)) 1), MeasurableSet S →
        ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) *
            (∫⁻ w in {w ∈ closedBall (0 : E d) δ | totalGraphDirection d w ∈ S}, g w) ≤
          ∫⁻ η in S, liftG η ∂σ) := by
  intro σ P liftG
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfst_cont : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
      (CapCoordinates.split d (η : E (d + 1))).1) := by
    have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).1) =
        fun η : sphere (0 : E (d + 1)) 1 => (η : E (d + 1)).ofLp 0 := rfl
    rw [heq]
    exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hsnd_cont : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
      (CapCoordinates.split d (η : E (d + 1))).2) := by
    have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).2) =
        fun η : sphere (0 : E (d + 1)) 1 =>
          WithLp.toLp 2 (fun i : Fin d => (η : E (d + 1)).ofLp i.succ) := by ext η i; rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i =>
        ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
  have hP_meas : MeasurableSet P := by
    change MeasurableSet ({η : sphere (0 : E (d + 1)) 1 |
        (0 : ℝ) < (CapCoordinates.split d (η : E (d + 1))).1} ∩
      (fun η : sphere (0 : E (d + 1)) 1 =>
        (CapCoordinates.split d (η : E (d + 1))).2) ⁻¹' closedBall (0 : E d) δ)
    exact (measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ))
      hfst_cont.measurable).inter
      ((measurableSet_closedBall : MeasurableSet (closedBall (0 : E d) δ)).preimage
        hsnd_cont.measurable)
  have hlift_meas : Measurable liftG := (hg.comp hsnd_cont.measurable).indicator hP_meas
  have htot_meas_on : ∀ S : Set (sphere (0 : E (d + 1)) 1), MeasurableSet S →
      MeasurableSet {w ∈ closedBall (0 : E d) δ | totalGraphDirection d w ∈ S} := by
    intro S hS
    have hvec_cont : Continuous (orthogonalGraphVec d) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      refine Fin.cases ?_ ?_ j
      · exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
      · intro i; exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    have hpre_eq : {w ∈ closedBall (0 : E d) δ | totalGraphDirection d w ∈ S} =
        closedBall (0 : E d) δ ∩ (orthogonalGraphVec d) ⁻¹' (Subtype.val '' S) := by
      ext w; constructor
      · rintro ⟨hw, hwS⟩
        have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans (by linarith)
        rw [totalGraphDirection_eq hw1] at hwS
        exact ⟨hw, orthogonalGraph d w hw1, hwS, rfl⟩
      · rintro ⟨hw, ⟨η, hηS, heq⟩⟩
        have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans (by linarith)
        refine ⟨hw, ?_⟩
        rw [totalGraphDirection_eq hw1]
        have hsub : orthogonalGraph d w hw1 = η := Subtype.ext heq.symm
        rwa [hsub]
    rw [hpre_eq]
    have hS_img : MeasurableSet (Subtype.val '' S) :=
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.mpr hS
    exact measurableSet_closedBall.inter (hvec_cont.measurable hS_img)
  let Bδ := closedBall (0 : E d) δ
  let πMap : sphere (0 : E (d + 1)) 1 → E d := fun η => (CapCoordinates.split d (η : E (d + 1))).2
  have hπ_meas : Measurable πMap := hsnd_cont.measurable
  have hmap_le : (σ.restrict P).map πMap ≤
      ENNReal.ofReal ((1 + 4 * δ) ^ d) • (volume.restrict Bδ) := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.map_apply hπ_meas hA, Measure.restrict_apply (hπ_meas hA),
      smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    have heq_set : πMap ⁻¹' A ∩ P = graphPatchSet d (A ∩ Bδ) := by
      ext η; simp [P, Bδ, πMap, graphPatchSet, and_left_comm]
    rw [heq_set]
    exact (orthogonal_graph_measure_sandwich hd (hA.inter measurableSet_closedBall) hδ0 hδ
      inter_subset_right).2
  have hmap_ge : ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) • (volume.restrict Bδ) ≤
      (σ.restrict P).map πMap := by
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.map_apply hπ_meas hA, Measure.restrict_apply (hπ_meas hA),
      smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    have heq_set : πMap ⁻¹' A ∩ P = graphPatchSet d (A ∩ Bδ) := by
      ext η; simp [P, Bδ, πMap, graphPatchSet, and_left_comm]
    rw [heq_set]
    exact (orthogonal_graph_measure_sandwich hd (hA.inter measurableSet_closedBall) hδ0 hδ
      inter_subset_right).1
  refine ⟨hlift_meas, ?_, ?_⟩
  · rw [show ∫⁻ η, liftG η ∂σ = ∫⁻ η, g (πMap η) ∂(σ.restrict P) from lintegral_indicator hP_meas _,
      ← lintegral_map hg hπ_meas]
    calc
      ∫⁻ w, g w ∂((σ.restrict P).map πMap)
        ≤ ∫⁻ w, g w ∂(ENNReal.ofReal ((1 + 4 * δ) ^ d) • volume.restrict Bδ) :=
          lintegral_mono' hmap_le le_rfl
      _ = ENNReal.ofReal ((1 + 4 * δ) ^ d) * ∫⁻ w in Bδ, g w := by
          rw [lintegral_smul_measure, smul_eq_mul]
  · intro S hS
    let W_S := {w ∈ Bδ | totalGraphDirection d w ∈ S}
    have hWS_meas : MeasurableSet W_S := htot_meas_on S hS
    have hpre_sub : πMap ⁻¹' W_S ∩ P ⊆ S ∩ P := by
      rintro η ⟨⟨hwB, hwS⟩, hη0, _⟩
      have hw1 : ‖πMap η‖ ≤ 1 := (mem_closedBall_zero_iff.mp hwB).trans (by linarith)
      rw [totalGraphDirection_eq hw1] at hwS
      have hη_eq : orthogonalGraph d (πMap η) hw1 = η := by
        apply Subtype.ext
        apply (CapCoordinates.split d).injective
        apply Prod.ext
        · change Real.sqrt (1 - ‖πMap η‖ ^ 2) = (CapCoordinates.split d (η : E (d + 1))).1
          have hsq : (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 + ‖πMap η‖ ^ 2 = 1 := by
            rw [← CapCoordinates.split_norm, ConeSurface.unit_norm]; ring
          have : 1 - ‖πMap η‖ ^ 2 = (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 := by linarith
          rw [this, Real.sqrt_sq hη0.le]
        · exact orthogonalGraphVec_split_snd d (πMap η)
      exact ⟨hη_eq ▸ hwS, hη0, hwB⟩
    calc
      ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) * ∫⁻ w in W_S, g w
        = ∫⁻ w, W_S.indicator g w ∂(ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) • volume.restrict Bδ) := by
            have hWB : W_S ∩ Bδ = W_S := inter_eq_left.mpr (fun _ hw => hw.1)
            rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator hWS_meas,
              Measure.restrict_restrict hWS_meas, hWB]
      _ ≤ ∫⁻ w, W_S.indicator g w ∂((σ.restrict P).map πMap) :=
            lintegral_mono' hmap_ge le_rfl
      _ = ∫⁻ η in πMap ⁻¹' W_S ∩ P, g (πMap η) ∂σ := by
            rw [lintegral_map (hg.indicator hWS_meas) hπ_meas]
            change ∫⁻ η, (πMap ⁻¹' W_S).indicator (g ∘ πMap) η ∂(σ.restrict P) = _
            rw [lintegral_indicator (hπ_meas hWS_meas), Measure.restrict_restrict (hπ_meas hWS_meas)]
            rfl
      _ ≤ ∫⁻ η in S ∩ P, g (πMap η) ∂σ := lintegral_mono_set hpre_sub
      _ = ∫⁻ η in S, liftG η ∂σ := by
            dsimp [liftG, πMap]
            rw [← lintegral_indicator hS, ← lintegral_indicator (hS.inter hP_meas)]
            congr 1; ext η
            by_cases h1 : η ∈ S <;> by_cases h2 : η ∈ P <;> simp [h1, h2]

/-! ## 4. Unconditional Euclidean-to-Sphere Maximal Norm Transfers -/

/-- Centered open-ball Hardy–Littlewood maximal operator on `ℝ^d` (`E d`), valued in `[0, ∞]`. -/
def euclideanBallMaximal (d : ℕ) (F : E d → ℂ) (x : E d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r,
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖F y‖ₑ ∂volume

/-- Centered closed-ball Hardy–Littlewood maximal operator on `ℝ^d` (`E d`), valued in `[0, ∞]`. -/
def euclideanClosedBallMaximal (d : ℕ) (F : E d → ℂ) (x : E d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r,
    (volume (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, ‖F y‖ₑ ∂volume

/-- Open-ball and closed-ball Hardy–Littlewood maximal operators coincide everywhere on `ℝ^d`. -/
theorem euclideanClosedBallMaximal_eq_ball {d : ℕ} (hd : 1 ≤ d) (F : E d → ℂ) (x : E d) :
    euclideanClosedBallMaximal d F x = euclideanBallMaximal d F x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (E d) := ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, by
    intro h
    have := congrArg (fun v => v.ofLp ⟨0, hd⟩) h
    simp [EuclideanSpace.single] at this⟩
  unfold euclideanClosedBallMaximal euclideanBallMaximal
  apply iSup_congr; intro r
  apply iSup_congr; intro _
  have hvol_eq : volume (closedBall x r) = volume (ball x r) :=
    Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure (E d)) x r
  have hae : (closedBall x r : Set (E d)) =ᵐ[volume] ball x r := by
    apply ae_eq_set.mpr
    refine ⟨?_, by simp [Set.sdiff_eq_empty.mpr ball_subset_closedBall]⟩
    have hfin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hfin, hvol_eq,
      tsub_self]
  rw [hvol_eq, setLIntegral_congr hae]

/-- Truncated closed-ball maximal operator on `ℝ^d` with radii restricted to `0 < r ≤ R`. -/
def euclideanTruncatedMaximal (d : ℕ) (R : ℝ) (g : E d → ℝ≥0∞) (x : E d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) R,
    (volume (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, g y ∂volume

/-- Pointwise chart domination at scale `(δ, ε)` for `euclideanTruncatedMaximal`. -/
private theorem chart_truncated_maximal_le {d : ℕ} (hd : 1 ≤ d)
    {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (F₀ : E d → ℂ) (hF₀_meas : Measurable F₀) :
    let ε := δ / (4 * R)
    let P := graphPatchSet d (closedBall (0 : E d) δ)
    let f_ε : sphere (0 : E (d + 1)) 1 → ℂ :=
      P.indicator (fun η => F₀ (ε⁻¹ • (CapCoordinates.split d (η : E (d + 1))).2))
    let κ₁ := (1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)
    ∀ x ∈ closedBall (0 : E d) R,
      euclideanTruncatedMaximal d R (fun y => ‖F₀ y‖ₑ) x ≤
        ENNReal.ofReal κ₁ *
          SphericalMaximal.chordalCapMaximal (d + 1) f_ε (totalGraphDirection d (ε • x)) := by
  intro ε P f_ε κ₁ x hxR
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let w := ε • x
  have hw_le : ‖w‖ ≤ δ / 2 := by
    rw [mem_closedBall_zero_iff] at hxR
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    dsimp [ε]
    have : (δ / (4 * R)) * ‖x‖ ≤ (δ / (4 * R)) * R :=
      mul_le_mul_of_nonneg_left hxR (by positivity)
    have hcancel : (δ / (4 * R)) * R = δ / 4 := by field_simp [hR.ne']
    linarith
  have hw1 : ‖w‖ ≤ 1 := by linarith
  rw [totalGraphDirection_eq hw1]
  unfold euclideanTruncatedMaximal
  apply iSup₂_le
  intro r ⟨hr0, hrR⟩
  let t := ε * r
  have ht0 : 0 < t := mul_pos hε_pos hr0
  have ht_le : t ≤ δ / 4 := by
    dsimp [t, ε]
    have : (δ / (4 * R)) * r ≤ (δ / (4 * R)) * R :=
      mul_le_mul_of_nonneg_left hrR (by positivity)
    have hcancel : (δ / (4 * R)) * R = δ / 4 := by field_simp [hR.ne']
    linarith
  let t' := (1 + 2 * δ) * t
  have ht'_pos : 0 < t' := mul_pos (by positivity) ht0
  have ht'_le2 : t' ≤ 2 := by
    have : t' ≤ (1 + 2 * δ) * (δ / 4) := mul_le_mul_of_nonneg_left ht_le (by positivity)
    nlinarith
  let g_ε : E d → ℝ≥0∞ := fun u => ‖F₀ (ε⁻¹ • u)‖ₑ
  have hg_ε_meas : Measurable g_ε := (hF₀_meas.comp (measurable_id.const_smul ε⁻¹)).eNorm
  have havg_scale : (volume (closedBall x r))⁻¹ * (∫⁻ y in closedBall x r, ‖F₀ y‖ₑ) =
      (volume (closedBall w t))⁻¹ * (∫⁻ u in closedBall w t, g_ε u) := by
    let f_smul : E d → E d := fun y => ε • y
    have hf_smul : Measurable f_smul := measurable_id.const_smul ε
    have hmap : Measure.map f_smul (volume : Measure (E d)) =
        ENNReal.ofReal ((ε ^ d)⁻¹) • (volume : Measure (E d)) := by
      dsimp [f_smul]
      rw [Measure.map_addHaar_smul volume hε_pos.ne', finrank_euclideanSpace, Fintype.card_fin,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε_pos.le d))]
    have hpre_ball : f_smul ⁻¹' closedBall w t = closedBall x r := by
      ext y
      change ‖ε • y - ε • x‖ ≤ ε * r ↔ ‖y - x‖ ≤ r
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε_pos.le,
        mul_le_mul_iff_of_pos_left hε_pos]
    have hint_eq : (∫⁻ u in closedBall w t, g_ε u) =
        ENNReal.ofReal (ε ^ d) * ∫⁻ y in closedBall x r, ‖F₀ y‖ₑ := by
      have h1 := setLIntegral_map measurableSet_closedBall hg_ε_meas hf_smul
        (μ := (volume : Measure (E d))) (s := closedBall w t)
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hpre_ball] at h1
      have hcomp : ∀ y : E d, g_ε (f_smul y) = ‖F₀ y‖ₑ := fun y => by
        dsimp [g_ε, f_smul]; rw [inv_smul_smul₀ hε_pos.ne']
      simp_rw [hcomp] at h1
      have hpos_pow : 0 < ε ^ d := pow_pos hε_pos d
      rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hpos_pow.le, mul_inv_cancel₀ hpos_pow.ne',
        ENNReal.ofReal_one, one_mul]
    have hvol_scale : volume (closedBall w t) =
        ENNReal.ofReal (ε ^ d) * volume (closedBall x r) := by
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall, Fintype.card_fin,
        ENNReal.ofReal_pow hε_pos.le, show t = ε * r from rfl,
        ENNReal.ofReal_mul hε_pos.le, mul_pow, mul_assoc]
    have hpos_pow : 0 < ε ^ d := pow_pos hε_pos d
    have hne0 : ENNReal.ofReal (ε ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos_pow).ne'
    have hnetop : ENNReal.ofReal (ε ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [hint_eq, hvol_scale, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop),
      mul_comm (ENNReal.ofReal (ε ^ d))⁻¹, mul_assoc, ← mul_assoc (ENNReal.ofReal (ε ^ d))⁻¹,
      ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
  rw [havg_scale]
  let σ := (volume : Measure (E (d + 1))).toSphere
  let Cap := ClosedCaps.closed (orthogonalGraph d w hw1) t'
  have hCap_meas : MeasurableSet Cap :=
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  obtain ⟨_, _, hsand_lo⟩ := graphPatch_lintegral_sandwich hd hδ0.le hδ g_ε hg_ε_meas
  have hball_sub : closedBall w t ⊆
      {u ∈ closedBall (0 : E d) δ | totalGraphDirection d u ∈ Cap} := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hu_δ : ‖u‖ ≤ δ := by
      have := norm_add_le (u - w) w
      rw [sub_add_cancel] at this
      linarith
    have hu1 : ‖u‖ ≤ 1 := by linarith
    refine ⟨mem_closedBall_zero_iff.mpr hu_δ, ?_⟩
    rw [totalGraphDirection_eq hu1]
    change ‖orthogonalGraphVec d u - orthogonalGraphVec d w‖ ≤ (1 + 2 * δ) * t
    exact (orthogonalGraphVec_chord hδ0.le (by linarith) hu_δ (by linarith)).2.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  have hnum_le : ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1)) * (∫⁻ u in closedBall w t, g_ε u) ≤
      ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ := by
    have heq_norm : (fun η => ‖f_ε η‖ₑ) =
        P.indicator (fun η => g_ε (CapCoordinates.split d (η : E (d + 1))).2) := by
      ext η; by_cases hη : η ∈ P <;> simp [f_ε, g_ε, hη]
    rw [heq_norm]
    exact (mul_le_mul_of_nonneg_left (lintegral_mono_set hball_sub) zero_le).trans
      (hsand_lo Cap hCap_meas)
  have hcap_sub_patch : Cap ⊆ graphPatchSet d (closedBall w t') :=
    closedCap_subset_graphPatchSet hδ0.le hδ hw_le ht0 ht_le
  have hball_t'_sub : closedBall w t' ⊆ closedBall (0 : E d) δ := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (u - w) w
    rw [sub_add_cancel] at this
    have ht'_38 : t' ≤ 3 * δ / 8 := by dsimp [t']; nlinarith
    linarith
  have hσ_cap_le : σ Cap ≤
      ENNReal.ofReal ((1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d) * volume (closedBall w t) := by
    have h1 := (measure_mono hcap_sub_patch).trans
      (orthogonal_graph_measure_sandwich hd measurableSet_closedBall hδ0.le hδ hball_t'_sub).2
    have hvol_t' : volume (closedBall w t') =
        ENNReal.ofReal ((1 + 2 * δ) ^ d) * volume (closedBall w t) := by
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall, Fintype.card_fin,
        show t' = (1 + 2 * δ) * t from rfl, ENNReal.ofReal_mul (by positivity), mul_pow,
        ENNReal.ofReal_pow (by positivity), mul_assoc]
    rw [hvol_t', ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact h1
  have hvol_pos : 0 < volume (closedBall w t) :=
    lt_of_lt_of_le (measure_ball_pos volume w ht0) (measure_mono ball_subset_closedBall)
  have hvol_fin : volume (closedBall w t) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hσ_pos : 0 < σ Cap := by
    have harea_pos : 0 < σ.real Cap := by
      let θ := t' / 2
      have hθ0 : 0 < θ := by dsimp [θ]; positivity
      have hθ_pi2 : θ < π / 2 := by
        dsimp [θ]
        have ht'_small : t' ≤ 3 / 32 := by dsimp [t']; nlinarith
        linarith [Real.pi_gt_three]
      have hchord : 2 * Real.sin (θ / 2) ≤ t' := by
        have hsin_le := Real.sin_le (show 0 ≤ θ / 2 by positivity)
        dsimp [θ] at hsin_le ⊢
        linarith
      have hlow := (SphericalMaximal.acute_cap_area_lower (by omega : 0 < d) hθ0 hθ_pi2.le
        (orthogonalGraph d w hw1)).2
      have hsub_c : ClosedCaps.closed (orthogonalGraph d w hw1) (2 * Real.sin (θ / 2)) ⊆ Cap :=
        fun η hη => le_trans hη hchord
      have hpos_lhs : 0 < ((volume : Measure (E d)).toSphere.real univ / (d : ℝ)) *
          Real.sin θ ^ d := by
        have htot_pos : 0 < (volume : Measure (E d)).toSphere.real univ := by
          rw [ConeSurface.total (by omega : 1 ≤ d)]
          exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos pi_pos _))
            (Real.Gamma_pos_of_pos (by positivity))
        exact mul_pos (div_pos htot_pos (by positivity))
          (pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)) d)
      exact lt_of_lt_of_le hpos_lhs (hlow.trans (measureReal_mono hsub_c))
    exact (ENNReal.toReal_pos_iff.mp harea_pos).1
  have hσ_fin : σ Cap ≠ ⊤ := measure_ne_top σ Cap
  have hc_lo_pos : 0 < (1 - 2 * δ) ^ (d + 1) := pow_pos (by linarith) _
  have hcap_le_max : (σ Cap)⁻¹ * (∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ) ≤
      SphericalMaximal.chordalCapMaximal (d + 1) f_ε (orthogonalGraph d w hw1) :=
    le_iSup₂_of_le t' ⟨ht'_pos, ht'_le2⟩ le_rfl
  -- Direct cross-multiplied comparison in `ℝ≥0∞`:
  let A_lo := ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1))
  let B_hi := ENNReal.ofReal ((1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d)
  have hA_ne0 : A_lo ≠ 0 := (ENNReal.ofReal_pos.mpr hc_lo_pos).ne'
  have hA_fin : A_lo ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκ₁_eq : ENNReal.ofReal κ₁ = B_hi * A_lo⁻¹ := by
    dsimp [κ₁, B_hi, A_lo]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc_lo_pos]
  have hinv_vol : (volume (closedBall w t))⁻¹ ≤ B_hi * (σ Cap)⁻¹ := by
    have hmul : σ Cap * (volume (closedBall w t))⁻¹ ≤ B_hi := by
      calc
        σ Cap * (volume (closedBall w t))⁻¹
          ≤ (B_hi * volume (closedBall w t)) * (volume (closedBall w t))⁻¹ :=
            mul_le_mul_of_nonneg_right hσ_cap_le zero_le
        _ = B_hi := by rw [mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_fin, mul_one]
    calc
      (volume (closedBall w t))⁻¹
        = (σ Cap)⁻¹ * (σ Cap * (volume (closedBall w t))⁻¹) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hσ_pos.ne' hσ_fin, one_mul]
      _ ≤ (σ Cap)⁻¹ * B_hi := mul_le_mul_of_nonneg_left hmul zero_le
      _ = B_hi * (σ Cap)⁻¹ := mul_comm _ _
  have hint_bound : (∫⁻ u in closedBall w t, g_ε u) ≤
      A_lo⁻¹ * ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ := by
    calc
      (∫⁻ u in closedBall w t, g_ε u)
        = A_lo⁻¹ * (A_lo * ∫⁻ u in closedBall w t, g_ε u) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA_ne0 hA_fin, one_mul]
      _ ≤ A_lo⁻¹ * ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ := mul_le_mul_of_nonneg_left hnum_le zero_le
  calc
    (volume (closedBall w t))⁻¹ * (∫⁻ u in closedBall w t, g_ε u)
      ≤ (B_hi * (σ Cap)⁻¹) * (A_lo⁻¹ * ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ) :=
        mul_le_mul hinv_vol hint_bound zero_le zero_le
    _ = (B_hi * A_lo⁻¹) * ((σ Cap)⁻¹ * ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ) := by ac_rfl
    _ = ENNReal.ofReal κ₁ * ((σ Cap)⁻¹ * ∫⁻ η in Cap, ‖f_ε η‖ₑ ∂σ) := by rw [hκ₁_eq]
    _ ≤ ENNReal.ofReal κ₁ *
          SphericalMaximal.chordalCapMaximal (d + 1) f_ε (orthogonalGraph d w hw1) :=
        mul_le_mul_of_nonneg_left hcap_le_max zero_le

/-- **Unconditional Weak-`(1, 1)` Tangent-Hyperplane Transfer (`euclidean_weakL1_le_spherical_weakL1`):**
For every dimension `d ≥ 1` and every `M ∈ [0, ∞]`, any weak-`(1, 1)` bound `M` for
`chordalCapMaximal (d + 1)` on `S^d` transfers with constant `1` to `euclideanBallMaximal d`
on `ℝ^d`. -/
theorem euclidean_weakL1_le_spherical_weakL1 {d : ℕ} (hd : 1 ≤ d) {M : ℝ≥0∞}
    (hSph : ∀ f : sphere (0 : E (d + 1)) 1 → ℂ,
      Integrable f ((volume : Measure (E (d + 1))).toSphere) →
      SphericalMaximal.weakL1 ((volume : Measure (E (d + 1))).toSphere)
        (SphericalMaximal.chordalCapMaximal (d + 1) f) ≤
        M * ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E (d + 1))).toSphere)
    (F : E d → ℂ) (hF : Integrable F (volume : Measure (E d))) :
    SphericalMaximal.weakL1 (volume : Measure (E d)) (euclideanBallMaximal d F) ≤
      M * ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hF0 : (∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d))) = 0
  · have hae0 : (fun x => ‖F x‖ₑ) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff' hF.1.eNorm).mp hF0
    have hmax0 : ∀ x : E d, euclideanBallMaximal d F x = 0 := fun x => by
      unfold euclideanBallMaximal
      simp only [ENNReal.iSup_eq_zero]
      intro r _
      have hint0 : ∫⁻ y in ball x r, ‖F y‖ₑ ∂volume = 0 := by
        rw [lintegral_congr_ae (ae_restrict_of_ae hae0)]; simp
      rw [hint0, mul_zero]
    unfold SphericalMaximal.weakL1
    simp [hmax0]
  by_cases hM_top : M = ⊤
  · rw [hM_top, ENNReal.top_mul hF0]; exact le_top
  let C : ℝ := M.toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hM_eq : M = ENNReal.ofReal C := (ENNReal.ofReal_toReal hM_top).symm
  let F₀ : E d → ℂ := hF.1.mk F
  have hF₀_meas : Measurable F₀ := hF.1.measurable_mk
  have hF₀_ae : F =ᵐ[volume] F₀ := hF.1.ae_eq_mk
  have hF₀_int : Integrable F₀ volume := hF.congr hF₀_ae
  have hL1_eq : (∫⁻ x, ‖F₀ x‖ₑ ∂volume) = ∫⁻ x, ‖F x‖ₑ ∂volume :=
    lintegral_congr_ae (hF₀_ae.symm.fun_comp (fun z : ℂ => ‖z‖ₑ))
  have hmax_F₀ : ∀ x : E d, euclideanBallMaximal d F x = euclideanClosedBallMaximal d F₀ x := by
    intro x
    rw [← euclideanClosedBallMaximal_eq_ball hd F x]
    unfold euclideanClosedBallMaximal
    apply iSup_congr; intro r; apply iSup_congr; intro _
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (hF₀_ae.fun_comp (fun z : ℂ => ‖z‖ₑ)))
  unfold SphericalMaximal.weakL1
  apply iSup₂_le
  intro lam hlam
  simp_rw [hmax_F₀]
  let E_seq : ℕ → Set (E d) := fun N =>
    {x ∈ closedBall (0 : E d) ((N : ℝ) + 1) |
      ENNReal.ofReal lam < euclideanTruncatedMaximal d ((N : ℝ) + 1) (fun y => ‖F₀ y‖ₑ) x}
  have hE_mono : Monotone E_seq := by
    intro N₁ N₂ hN x ⟨hxB, hxM⟩
    have hle : ((N₁ : ℝ) + 1) ≤ (N₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
    refine ⟨closedBall_subset_closedBall hle hxB, lt_of_lt_of_le hxM ?_⟩
    unfold euclideanTruncatedMaximal
    apply iSup_mono; intro r
    exact iSup_le_iff.mpr fun hr => le_iSup_of_le ⟨hr.1, hr.2.trans hle⟩ le_rfl
  have hE_union : (⋃ N : ℕ, E_seq N) =
      {x : E d | ENNReal.ofReal lam < euclideanClosedBallMaximal d F₀ x} := by
    ext x
    constructor
    · intro hxU
      rw [mem_iUnion] at hxU
      obtain ⟨N, _, hx⟩ := hxU
      exact lt_of_lt_of_le hx
        (iSup_mono fun r => iSup_le fun (hr : r ∈ Ioc (0 : ℝ) ((N : ℝ) + 1)) =>
          le_iSup_of_le hr.1 le_rfl)
    · intro hx
      change ENNReal.ofReal lam <
        ⨆ r : ℝ, ⨆ _ : 0 < r, (volume (closedBall x r))⁻¹ * ∫⁻ y in closedBall x r, ‖F₀ y‖ₑ at hx
      rw [lt_iSup_iff] at hx
      obtain ⟨r, hr_lt⟩ := hx
      by_cases hr0 : 0 < r
      · rw [iSup_pos hr0] at hr_lt
        obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ r)
        have hNR : max ‖x‖ r ≤ (N : ℝ) + 1 := hN.trans (by linarith)
        refine mem_iUnion.mpr ⟨N, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hNR), ?_⟩
        exact lt_of_lt_of_le hr_lt (le_iSup₂_of_le r ⟨hr0, (le_max_right _ _).trans hNR⟩ le_rfl)
      · rw [iSup_neg hr0] at hr_lt
        exact False.elim (not_lt_zero hr_lt)
  rw [← hE_union, hE_mono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let δ_fn : ℕ → ℝ := fun k => 1 / (8 * ((k : ℝ) + 1))
  let Φ_factor : ℝ → ℝ := fun δ =>
    ((1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)) *
      (1 + 4 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)
  have hbound_k : ∀ k : ℕ,
      ENNReal.ofReal lam * volume (E_seq N) ≤
        ENNReal.ofReal (Φ_factor (δ_fn k) * C) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume := by
    intro k
    let δ := δ_fn k
    have hδ0 : 0 < δ := by dsimp [δ, δ_fn]; positivity
    have hδ : δ ≤ 1 / 4 := by
      dsimp [δ, δ_fn]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let ε := δ / (4 * R)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let σ := (volume : Measure (E (d + 1))).toSphere
    let P := graphPatchSet d (closedBall (0 : E d) δ)
    let f_ε : sphere (0 : E (d + 1)) 1 → ℂ :=
      P.indicator (fun η => F₀ (ε⁻¹ • (CapCoordinates.split d (η : E (d + 1))).2))
    let g_ε : E d → ℝ≥0∞ := fun u => ‖F₀ (ε⁻¹ • u)‖ₑ
    have hg_ε_meas : Measurable g_ε := (hF₀_meas.comp (measurable_id.const_smul ε⁻¹)).eNorm
    obtain ⟨_, hL1_hi, _⟩ := graphPatch_lintegral_sandwich hd hδ0.le hδ g_ε hg_ε_meas
    have hg_ε_L1 : (∫⁻ u in closedBall (0 : E d) δ, g_ε u) ≤
        ENNReal.ofReal (ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume := by
      let f_smul : E d → E d := fun y => ε • y
      have hf_smul : Measurable f_smul := measurable_id.const_smul ε
      have hmap : Measure.map f_smul (volume : Measure (E d)) =
          ENNReal.ofReal ((ε ^ d)⁻¹) • (volume : Measure (E d)) := by
        dsimp [f_smul]
        rw [Measure.map_addHaar_smul volume hε_pos.ne', finrank_euclideanSpace, Fintype.card_fin,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε_pos.le d))]
      have hfull : (∫⁻ u, g_ε u ∂volume) = ENNReal.ofReal (ε ^ d) * ∫⁻ y, ‖F₀ y‖ₑ ∂volume := by
        have h1 := lintegral_map hg_ε_meas hf_smul (μ := (volume : Measure (E d)))
        rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
        have hcomp : ∀ y : E d, g_ε (f_smul y) = ‖F₀ y‖ₑ := fun y => by
          dsimp [g_ε, f_smul]; rw [inv_smul_smul₀ hε_pos.ne']
        simp_rw [hcomp] at h1
        have hp : 0 < ε ^ d := pow_pos hε_pos d
        rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne',
          ENNReal.ofReal_one, one_mul]
      exact (setLIntegral_le_lintegral _ _).trans_eq hfull
    have hf_ε_norm_eq : (fun η => ‖f_ε η‖ₑ) =
        P.indicator (fun η => g_ε (CapCoordinates.split d (η : E (d + 1))).2) := by
      ext η; by_cases hη : η ∈ P <;> simp [f_ε, g_ε, hη]
    have hf_ε_L1 : (∫⁻ η, ‖f_ε η‖ₑ ∂σ) ≤
        ENNReal.ofReal ((1 + 4 * δ) ^ d * ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume := by
      rw [hf_ε_norm_eq]
      calc
        _ ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * ∫⁻ u in closedBall (0 : E d) δ, g_ε u := hL1_hi
        _ ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * (ENNReal.ofReal (ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume) :=
            mul_le_mul_of_nonneg_left hg_ε_L1 zero_le
        _ = ENNReal.ofReal ((1 + 4 * δ) ^ d * ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hf_ε_meas : Measurable f_ε := by
      have hfst_c : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
          (CapCoordinates.split d (η : E (d + 1))).1) := by
        have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).1) =
            fun η : sphere (0 : E (d + 1)) 1 => (η : E (d + 1)).ofLp 0 := rfl
        rw [heq]; exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
      have hsnd_c : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
          (CapCoordinates.split d (η : E (d + 1))).2) := by
        have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).2) =
            fun η : sphere (0 : E (d + 1)) 1 =>
              WithLp.toLp 2 (fun i : Fin d => (η : E (d + 1)).ofLp i.succ) := by ext η i; rfl
        rw [heq]; exact (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i =>
            ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
      have hPm : MeasurableSet P := by
        change MeasurableSet ({η : sphere (0 : E (d + 1)) 1 |
            (0 : ℝ) < (CapCoordinates.split d (η : E (d + 1))).1} ∩
          (fun η : sphere (0 : E (d + 1)) 1 =>
            (CapCoordinates.split d (η : E (d + 1))).2) ⁻¹' closedBall (0 : E d) δ)
        exact (measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ))
          hfst_c.measurable).inter
          ((measurableSet_closedBall : MeasurableSet (closedBall (0 : E d) δ)).preimage
            hsnd_c.measurable)
      exact (hF₀_meas.comp (hsnd_c.measurable.const_smul ε⁻¹)).indicator hPm
    have hf_ε_int : Integrable f_ε σ :=
      ⟨hf_ε_meas.aestronglyMeasurable,
       hf_ε_L1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₀_int.2)⟩
    let κ₁ := (1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)
    have hκ₁_pos : 0 < κ₁ := div_pos (by positivity) (pow_pos (by linarith) _)
    have hpt := chart_truncated_maximal_le hd hR hδ0 hδ F₀ hF₀_meas
    let lam' := lam / κ₁
    have hlam'_pos : 0 < lam' := div_pos hlam hκ₁_pos
    let Lvl_sph : Set (sphere (0 : E (d + 1)) 1) :=
      {η | ENNReal.ofReal lam' < SphericalMaximal.chordalCapMaximal (d + 1) f_ε η}
    let M_sph := toMeasurable σ Lvl_sph
    have hMsph_meas : MeasurableSet M_sph := measurableSet_toMeasurable σ Lvl_sph
    have hMsph_eq : σ M_sph = σ Lvl_sph := measure_toMeasurable Lvl_sph
    let W_pre := {w ∈ closedBall (0 : E d) δ | totalGraphDirection d w ∈ M_sph}
    have hE_to_W : ε • E_seq N ⊆ W_pre := by
      rintro _ ⟨x, ⟨hxR, hxlam⟩, rfl⟩
      have hw_δ : ‖ε • x‖ ≤ δ := by
        rw [mem_closedBall_zero_iff] at hxR
        rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        dsimp [ε]
        have : (δ / (4 * R)) * ‖x‖ ≤ (δ / (4 * R)) * R :=
          mul_le_mul_of_nonneg_left hxR (by positivity)
        have hc : (δ / (4 * R)) * R = δ / 4 := by field_simp [hR.ne']
        linarith
      refine ⟨mem_closedBall_zero_iff.mpr hw_δ, subset_toMeasurable σ Lvl_sph ?_⟩
      change ENNReal.ofReal (lam / κ₁) <
        SphericalMaximal.chordalCapMaximal (d + 1) f_ε (totalGraphDirection d (ε • x))
      have hlt_prod := lt_of_lt_of_le hxlam (hpt x hxR)
      have hlam_split : ENNReal.ofReal lam = ENNReal.ofReal κ₁ * ENNReal.ofReal (lam / κ₁) := by
        rw [← ENNReal.ofReal_mul hκ₁_pos.le, mul_div_cancel₀ _ hκ₁_pos.ne']
      rw [hlam_split] at hlt_prod
      by_contra hge
      have hle_m : SphericalMaximal.chordalCapMaximal (d + 1) f_ε (totalGraphDirection d (ε • x)) ≤
          ENNReal.ofReal (lam / κ₁) := le_of_not_gt hge
      exact not_lt_of_ge (mul_le_mul_of_nonneg_left hle_m zero_le) hlt_prod
    obtain ⟨_, _, hW_lo⟩ := graphPatch_lintegral_sandwich hd hδ0.le hδ (fun _ => 1) measurable_const
    have hW_meas_bound := hW_lo M_sph hMsph_meas
    simp only [setLIntegral_one] at hW_meas_bound
    have hP_ind_le : (∫⁻ η in M_sph, P.indicator (fun _ => (1 : ℝ≥0∞)) η ∂σ) ≤ σ Lvl_sph := by
      calc
        (∫⁻ η in M_sph, P.indicator (fun _ => (1 : ℝ≥0∞)) η ∂σ)
          ≤ ∫⁻ _ in M_sph, (1 : ℝ≥0∞) ∂σ :=
            lintegral_mono (fun η => by by_cases hη : η ∈ P <;> simp [hη])
        _ = σ M_sph := setLIntegral_one M_sph
        _ = σ Lvl_sph := hMsph_eq
    have hvol_E_le : ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d) * volume (E_seq N) ≤
        σ Lvl_sph := by
      have hsmul_vol : volume (ε • E_seq N) = ENNReal.ofReal (ε ^ d) * volume (E_seq N) := by
        rw [Measure.addHaar_smul_of_nonneg volume hε_pos.le, finrank_euclideanSpace, Fintype.card_fin]
      rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), mul_assoc, ← hsmul_vol]
      exact (mul_le_mul_of_nonneg_left (measure_mono hE_to_W) zero_le).trans
        (hW_meas_bound.trans hP_ind_le)
    have hweak_sph : ENNReal.ofReal lam' * σ Lvl_sph ≤
        ENNReal.ofReal C * ∫⁻ η, ‖f_ε η‖ₑ ∂σ := by
      rw [← hM_eq]
      exact (le_iSup₂_of_le lam' hlam'_pos le_rfl).trans (hSph f_ε hf_ε_int)
    have hcomb := (mul_le_mul_of_nonneg_left hvol_E_le zero_le).trans
      (hweak_sph.trans (mul_le_mul_of_nonneg_left hf_ε_L1 zero_le))
    have hlo_pos : 0 < (1 - 2 * δ) ^ (d + 1) * ε ^ d :=
      mul_pos (pow_pos (by linarith) _) (pow_pos hε_pos d)
    have hlhs_eq : ENNReal.ofReal lam * volume (E_seq N) =
        ENNReal.ofReal (κ₁ / ((1 - 2 * δ) ^ (d + 1) * ε ^ d)) *
          (ENNReal.ofReal lam' *
            (ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d) * volume (E_seq N))) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hκ₁_pos.le hlo_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hκ₁_pos.le hlo_pos.le) hlam'_pos.le)]
      congr 1
      apply congrArg ENNReal.ofReal
      dsimp [lam']
      have h12 : (1 - 2 * δ) ^ (d + 1) ≠ 0 := (pow_pos (by linarith) _).ne'
      have hεd : ε ^ d ≠ 0 := (pow_pos hε_pos d).ne'
      field_simp [hκ₁_pos.ne', h12, hεd]
    rw [hlhs_eq]
    refine (mul_le_mul_of_nonneg_left hcomb zero_le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hκ₁_pos.le hlo_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hκ₁_pos.le hlo_pos.le) hC_nn)]
    congr 1
    apply congrArg ENNReal.ofReal
    dsimp [Φ_factor, κ₁, δ]
    have h12 : (1 - 2 * δ_fn k) ^ (d + 1) ≠ 0 := (pow_pos (by dsimp [δ] at hδ; linarith) _).ne'
    have hεd : ε ^ d ≠ 0 := (pow_pos hε_pos d).ne'
    field_simp [h12, hεd]
  have htend_δ : Tendsto δ_fn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htend_Φ : Tendsto (fun k : ℕ => Φ_factor (δ_fn k)) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun k => (1 + 4 * δ_fn k) ^ d) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (htend_δ.const_mul 4)).pow d)
    have ht2 : Tendsto (fun k => (1 + 2 * δ_fn k) ^ d) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (htend_δ.const_mul 2)).pow d)
    have ht3 : Tendsto (fun k => (1 - 2 * δ_fn k) ^ (d + 1)) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (htend_δ.const_mul 2)).pow (d + 1))
    have hcomb := (((ht1.mul ht2).div ht3 (by norm_num)).mul ht1).div ht3 (by norm_num)
    rw [show ((1 : ℝ) * 1 / 1 * 1 / 1) = 1 by norm_num] at hcomb
    exact hcomb.congr (fun _ => rfl)
  have htend_rhs : Tendsto
      (fun k : ℕ => ENNReal.ofReal (Φ_factor (δ_fn k) * C) * ∫⁻ x, ‖F₀ x‖ₑ ∂volume)
      atTop (𝓝 (ENNReal.ofReal C * ∫⁻ x, ‖F₀ x‖ₑ ∂volume)) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (by simpa using htend_Φ.mul_const C))
      (Or.inr hF₀_int.2.ne)
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
    (Eventually.of_forall hbound_k)
  rwa [← hM_eq, hL1_eq] at hlim

/-- **Corollary (`c_d_le_spherical_weak_norm`):**
In `ℝ≥0∞`, `c_d(ℝ^d) ≤ ‖ℳ_{S^d}‖_{L¹(S^d) → L^{1,∞}(S^d)}` for all `d ≥ 1`. -/
theorem c_d_le_spherical_weak_norm {d : ℕ} (hd : 1 ≤ d) :
    let σ := (volume : Measure (E (d + 1))).toSphere
    sInf {M : ℝ≥0∞ | ∀ F : E d → ℂ, Integrable F volume →
        SphericalMaximal.weakL1 volume (euclideanBallMaximal d F) ≤ M * ∫⁻ x, ‖F x‖ₑ ∂volume} ≤
      sInf {M : ℝ≥0∞ | ∀ f : sphere (0 : E (d + 1)) 1 → ℂ, Integrable f σ →
        SphericalMaximal.weakL1 σ (SphericalMaximal.chordalCapMaximal (d + 1) f) ≤
          M * ∫⁻ y, ‖f y‖ₑ ∂σ} := by
  intro σ
  apply sInf_le_sInf
  intro M hM F hF
  exact euclidean_weakL1_le_spherical_weakL1 hd hM F hF

/-- **Unconditional Strong-`(p, p)` Tangent-Hyperplane Transfer (`euclidean_Lp_le_spherical_Lp`):**
For every `d ≥ 1`, `1 ≤ p < ∞`, and `0 ≤ C`, any `L^p(S^d)` bound `C` for `chordalCapMaximal`
transfers with constant `1` to `euclideanBallMaximal d` on `ℝ^d`. -/
theorem euclidean_Lp_le_spherical_Lp {d : ℕ} (hd : 1 ≤ d) {p C : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hSph_Lp : ∀ f : sphere (0 : E (d + 1)) 1 → ℂ,
      Integrable f ((volume : Measure (E (d + 1))).toSphere) →
      (∫⁻ η, (SphericalMaximal.chordalCapMaximal (d + 1) f η) ^ p
          ∂(volume : Measure (E (d + 1))).toSphere) ≤
        ENNReal.ofReal (C ^ p) *
          ∫⁻ η, ‖f η‖ₑ ^ p ∂(volume : Measure (E (d + 1))).toSphere)
    (F : E d → ℂ) (hF_meas : AEStronglyMeasurable F (volume : Measure (E d)))
    (hF_Lp : (∫⁻ x, ‖F x‖ₑ ^ p ∂(volume : Measure (E d))) ≠ ⊤) :
    (∫⁻ x, (euclideanBallMaximal d F x) ^ p ∂(volume : Measure (E d))) ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖F x‖ₑ ^ p ∂(volume : Measure (E d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let F₀ : E d → ℂ := hF_meas.mk F
  have hF₀_meas : Measurable F₀ := hF_meas.measurable_mk
  have hF₀_ae : F =ᵐ[volume] F₀ := hF_meas.ae_eq_mk
  have hLp_eq : (∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume) = ∫⁻ x, ‖F x‖ₑ ^ p ∂volume :=
    lintegral_congr_ae (hF₀_ae.symm.fun_comp (fun z : ℂ => ‖z‖ₑ ^ p))
  have hmax_F₀ : ∀ x : E d, euclideanBallMaximal d F x = euclideanClosedBallMaximal d F₀ x := by
    intro x
    rw [← euclideanClosedBallMaximal_eq_ball hd F x]
    unfold euclideanClosedBallMaximal
    apply iSup_congr; intro r; apply iSup_congr; intro _
    congr 1
    exact lintegral_congr_ae (ae_restrict_of_ae (hF₀_ae.fun_comp (fun z : ℂ => ‖z‖ₑ)))
  simp_rw [hmax_F₀]
  let g_seq : ℕ → E d → ℝ≥0∞ := fun N =>
    (closedBall (0 : E d) ((N : ℝ) + 1)).indicator
      (fun x => (euclideanTruncatedMaximal d ((N : ℝ) + 1) (fun y => ‖F₀ y‖ₑ) x) ^ p)
  have hlsc_ball : ∀ (r : ℝ) (_hr : 0 < r) (g : E d → ℝ≥0∞) (_hg : Measurable g),
      LowerSemicontinuous (fun x : E d => (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, g y) := by
    intro r hr g hg
    have hrew : (fun x : E d => (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, g y) =
        fun x : E d => ∫⁻ y in ball x r, (volume (ball (0 : E d) r))⁻¹ * g y := by
      ext x
      have hv : volume (ball x r) = volume (ball (0 : E d) r) := by
        rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      rw [hv, lintegral_const_mul _ hg]
    rw [hrew]
    let g' := fun y : E d => (volume (ball (0 : E d) r))⁻¹ * g y
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    rw [isOpen_iff_forall_mem_open]
    intro x₀ hx₀
    change a < ∫⁻ y in ball x₀ r, g' y at hx₀
    let r_m : ℕ → ℝ := fun m => r - r / ((m : ℝ) + 2)
    have hrm_mono : Monotone (fun m => ball x₀ (r_m m)) := by
      intro m₁ m₂ hm
      apply ball_subset_ball
      dsimp [r_m]
      have : r / ((m₂ : ℝ) + 2) ≤ r / ((m₁ : ℝ) + 2) :=
        div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
      linarith
    have hrm_union : (⋃ m : ℕ, ball x₀ (r_m m)) = ball x₀ r := by
      ext y; simp only [mem_iUnion, mem_ball]; constructor
      · rintro ⟨m, hy⟩
        exact hy.trans_le (by dsimp [r_m]; linarith [div_pos hr (by positivity : (0 : ℝ) < (m : ℝ) + 2)])
      · intro hy
        obtain ⟨m, hm⟩ := exists_nat_gt (r / (r - dist y x₀))
        refine ⟨m, ?_⟩
        dsimp [r_m]
        have hpos : 0 < r - dist y x₀ := sub_pos.mpr hy
        have hlt : r / ((m : ℝ) + 2) < r - dist y x₀ := by
          rw [div_lt_iff₀ (by positivity)]
          have hm2 : r / (r - dist y x₀) < (m : ℝ) + 2 := by linarith
          linarith [(div_lt_iff₀ hpos).mp hm2]
        linarith
    have hsup_eq : (⨆ m : ℕ, ∫⁻ y in ball x₀ (r_m m), g' y) = ∫⁻ y in ball x₀ r, g' y := by
      have hg'_meas : Measurable g' := hg.const_mul _
      have hind_mono : Monotone (fun m : ℕ => (ball x₀ (r_m m)).indicator g') :=
        fun m₁ m₂ hm y => indicator_le_indicator_of_subset (hrm_mono hm) (fun _ => zero_le) y
      have hind_sup : (fun y => ⨆ m : ℕ, (ball x₀ (r_m m)).indicator g' y) =
          (ball x₀ r).indicator g' := by
        ext y
        by_cases hy : y ∈ ball x₀ r
        · have hyU : y ∈ ⋃ m : ℕ, ball x₀ (r_m m) := hrm_union.symm ▸ hy
          rw [mem_iUnion] at hyU
          obtain ⟨m₀, hm₀⟩ := hyU
          rw [indicator_of_mem hy]
          exact le_antisymm
            (iSup_le fun m => by by_cases h : y ∈ ball x₀ (r_m m) <;> simp [h])
            (le_iSup_of_le m₀ (by simp [hm₀]))
        · have hnot : ∀ m : ℕ, y ∉ ball x₀ (r_m m) :=
            fun m hm => hy (hrm_union ▸ mem_iUnion.mpr ⟨m, hm⟩)
          simp [hy, hnot]
      simp_rw [← lintegral_indicator measurableSet_ball]
      rw [← lintegral_iSup (fun _ => hg'_meas.indicator measurableSet_ball) hind_mono, hind_sup]
    rw [← hsup_eq, lt_iSup_iff] at hx₀
    obtain ⟨m, hm_lt⟩ := hx₀
    let δ_step := r / ((m : ℝ) + 2)
    have hδ_pos : 0 < δ_step := div_pos hr (by positivity)
    refine ⟨ball x₀ δ_step, fun x hx => ?_, isOpen_ball, mem_ball_self hδ_pos⟩
    have hsub_b : ball x₀ (r_m m) ⊆ ball x r := by
      intro y hy
      rw [mem_ball] at hx hy ⊢
      have := dist_triangle y x₀ x
      rw [dist_comm x₀ x] at this
      dsimp [r_m, δ_step] at hx hy
      linarith
    exact lt_of_lt_of_le hm_lt (lintegral_mono_set hsub_b)
  have htrunc_eq_open : ∀ (R : ℝ) (x : E d),
      euclideanTruncatedMaximal d R (fun y => ‖F₀ y‖ₑ) x =
        ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) R,
          (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖F₀ y‖ₑ := by
    intro R x
    unfold euclideanTruncatedMaximal
    apply iSup_congr; intro r; apply iSup_congr; intro _
    have hnt : Nontrivial (E d) := ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, by
      intro h
      have := congrArg (fun v => v.ofLp ⟨0, hd⟩) h
      simp [EuclideanSpace.single] at this⟩
    have hvol_eq : volume (closedBall x r) = volume (ball x r) :=
      Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure (E d)) x r
    have hae : (closedBall x r : Set (E d)) =ᵐ[volume] ball x r := by
      apply ae_eq_set.mpr
      refine ⟨?_, by simp [Set.sdiff_eq_empty.mpr ball_subset_closedBall]⟩
      rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        hvol_eq, tsub_self]
    rw [hvol_eq, setLIntegral_congr hae]
  have htrunc_meas : ∀ R : ℝ,
      Measurable (fun x : E d => euclideanTruncatedMaximal d R (fun y => ‖F₀ y‖ₑ) x) := by
    intro R
    simp_rw [htrunc_eq_open R]
    refine (lowerSemicontinuous_iSup fun r => ?_).measurable
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · simp only [hr, iSup_pos]
      exact hlsc_ball r hr.1 (fun y => ‖F₀ y‖ₑ) hF₀_meas.eNorm
    · simp only [hr, iSup_neg, not_false_eq_true]
      exact lowerSemicontinuous_const
  have hg_meas : ∀ N : ℕ, Measurable (g_seq N) := fun N =>
    ((htrunc_meas ((N : ℝ) + 1)).pow_const p).indicator measurableSet_closedBall
  have hg_mono : Monotone g_seq := by
    intro N₁ N₂ hN x
    have hle : ((N₁ : ℝ) + 1) ≤ (N₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
    by_cases hx1 : x ∈ closedBall (0 : E d) ((N₁ : ℝ) + 1)
    · have hx2 : x ∈ closedBall (0 : E d) ((N₂ : ℝ) + 1) := closedBall_subset_closedBall hle hx1
      simp only [g_seq, indicator_of_mem hx1, indicator_of_mem hx2]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      unfold euclideanTruncatedMaximal
      apply iSup_mono; intro r
      exact iSup_le_iff.mpr fun hr => le_iSup_of_le ⟨hr.1, hr.2.trans hle⟩ le_rfl
    · simp [g_seq, hx1]
  have hg_sup : ∀ x : E d, (⨆ N : ℕ, g_seq N x) = (euclideanClosedBallMaximal d F₀ x) ^ p := by
    intro x
    let inner_seq : ℕ → ℝ≥0∞ := fun N =>
      (closedBall (0 : E d) ((N : ℝ) + 1)).indicator
        (euclideanTruncatedMaximal d ((N : ℝ) + 1) (fun y => ‖F₀ y‖ₑ)) x
    have hinner_mono : Monotone inner_seq := by
      intro N₁ N₂ hN
      have hle : ((N₁ : ℝ) + 1) ≤ (N₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
      by_cases hx1 : x ∈ closedBall (0 : E d) ((N₁ : ℝ) + 1)
      · have hx2 : x ∈ closedBall (0 : E d) ((N₂ : ℝ) + 1) := closedBall_subset_closedBall hle hx1
        simp only [inner_seq, indicator_of_mem hx1, indicator_of_mem hx2]
        exact iSup_mono fun r => iSup_le_iff.mpr fun hr => le_iSup_of_le ⟨hr.1, hr.2.trans hle⟩ le_rfl
      · simp [inner_seq, hx1]
    have hinner_sup : (⨆ N : ℕ, inner_seq N) = euclideanClosedBallMaximal d F₀ x := by
      apply le_antisymm
      · apply iSup_le; intro N
        by_cases hx : x ∈ closedBall (0 : E d) ((N : ℝ) + 1)
        · simp only [inner_seq, indicator_of_mem hx]
          exact iSup_mono fun r => iSup_le_iff.mpr fun hr => le_iSup_of_le hr.1 le_rfl
        · simp [inner_seq, hx]
      · unfold euclideanClosedBallMaximal
        apply iSup₂_le; intro r hr0
        obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ r)
        have hNR : max ‖x‖ r ≤ (N : ℝ) + 1 := hN.trans (by linarith)
        have hxB : x ∈ closedBall (0 : E d) ((N : ℝ) + 1) :=
          mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hNR)
        refine le_iSup_of_le N ?_
        simp only [inner_seq, indicator_of_mem hxB]
        exact le_iSup₂_of_le r ⟨hr0, (le_max_right _ _).trans hNR⟩ le_rfl
    have hg_eq_inner : ∀ N : ℕ, g_seq N x = (inner_seq N) ^ p := fun N => by
      by_cases hx : x ∈ closedBall (0 : E d) ((N : ℝ) + 1) <;>
        simp [g_seq, inner_seq, hx, ENNReal.zero_rpow_of_pos hp0]
    simp_rw [hg_eq_inner, ← hinner_sup]
    have ht1 : Tendsto inner_seq atTop (𝓝 (⨆ N : ℕ, inner_seq N)) :=
      tendsto_atTop_iSup hinner_mono
    have ht2 : Tendsto (fun N => (inner_seq N) ^ p) atTop (𝓝 ((⨆ N : ℕ, inner_seq N) ^ p)) :=
      (ENNReal.continuous_rpow_const.continuousAt).tendsto.comp ht1
    have ht3 : Tendsto (fun N => (inner_seq N) ^ p) atTop (𝓝 (⨆ N : ℕ, (inner_seq N) ^ p)) :=
      tendsto_atTop_iSup fun i j hij => ENNReal.rpow_le_rpow (hinner_mono hij) hp0.le
    exact tendsto_nhds_unique ht3 ht2
  have hlhs_sup : (∫⁻ x, (euclideanClosedBallMaximal d F₀ x) ^ p ∂volume) =
      ⨆ N : ℕ, ∫⁻ x, g_seq N x ∂volume := by
    simp_rw [← hg_sup]
    exact lintegral_iSup hg_meas hg_mono
  rw [hlhs_sup]
  apply iSup_le
  intro N
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let δ_fn : ℕ → ℝ := fun k => 1 / (8 * ((k : ℝ) + 1))
  let Ψ_factor : ℝ → ℝ := fun δ =>
    (((1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)) ^ p *
      (1 + 4 * δ) ^ d / (1 - 2 * δ) ^ (d + 1))
  have hbound_k : ∀ k : ℕ,
      (∫⁻ x, g_seq N x ∂volume) ≤
        ENNReal.ofReal (Ψ_factor (δ_fn k) * C ^ p) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
    intro k
    let δ := δ_fn k
    have hδ0 : 0 < δ := by dsimp [δ, δ_fn]; positivity
    have hδ : δ ≤ 1 / 4 := by
      dsimp [δ, δ_fn]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let ε := δ / (4 * R)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let σ := (volume : Measure (E (d + 1))).toSphere
    let P := graphPatchSet d (closedBall (0 : E d) δ)
    let f_ε : sphere (0 : E (d + 1)) 1 → ℂ :=
      P.indicator (fun η => F₀ (ε⁻¹ • (CapCoordinates.split d (η : E (d + 1))).2))
    let gp_ε : E d → ℝ≥0∞ := fun u => ‖F₀ (ε⁻¹ • u)‖ₑ ^ p
    have hgp_meas : Measurable gp_ε :=
      ((hF₀_meas.comp (measurable_id.const_smul ε⁻¹)).eNorm).pow_const p
    obtain ⟨_, hLp_hi, _⟩ := graphPatch_lintegral_sandwich hd hδ0.le hδ gp_ε hgp_meas
    let f_smul : E d → E d := fun y => ε • y
    have hf_smul : Measurable f_smul := measurable_id.const_smul ε
    have hmap : Measure.map f_smul (volume : Measure (E d)) =
        ENNReal.ofReal ((ε ^ d)⁻¹) • (volume : Measure (E d)) := by
      dsimp [f_smul]
      rw [Measure.map_addHaar_smul volume hε_pos.ne', finrank_euclideanSpace, Fintype.card_fin,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε_pos.le d))]
    have hgp_full : (∫⁻ u, gp_ε u ∂volume) =
        ENNReal.ofReal (ε ^ d) * ∫⁻ y, ‖F₀ y‖ₑ ^ p ∂volume := by
      have h1 := lintegral_map hgp_meas hf_smul (μ := (volume : Measure (E d)))
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
      have hcomp : ∀ y : E d, gp_ε (f_smul y) = ‖F₀ y‖ₑ ^ p := fun y => by
        dsimp [gp_ε, f_smul]; rw [inv_smul_smul₀ hε_pos.ne']
      simp_rw [hcomp] at h1
      have hpos_p : 0 < ε ^ d := pow_pos hε_pos d
      rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hpos_p.le, mul_inv_cancel₀ hpos_p.ne',
        ENNReal.ofReal_one, one_mul]
    have hf_ε_p_eq : (fun η => ‖f_ε η‖ₑ ^ p) =
        P.indicator (fun η => gp_ε (CapCoordinates.split d (η : E (d + 1))).2) := by
      ext η
      by_cases hη : η ∈ P <;> simp [f_ε, gp_ε, hη, ENNReal.zero_rpow_of_pos hp0]
    have hf_ε_Lp : (∫⁻ η, ‖f_ε η‖ₑ ^ p ∂σ) ≤
        ENNReal.ofReal ((1 + 4 * δ) ^ d * ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
      rw [hf_ε_p_eq]
      calc
        _ ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * ∫⁻ u in closedBall (0 : E d) δ, gp_ε u := hLp_hi
        _ ≤ ENNReal.ofReal ((1 + 4 * δ) ^ d) * (ENNReal.ofReal (ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume) :=
            mul_le_mul_of_nonneg_left ((setLIntegral_le_lintegral _ _).trans_eq hgp_full) zero_le
        _ = ENNReal.ofReal ((1 + 4 * δ) ^ d * ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hf_ε_meas : Measurable f_ε := by
      have hfst_c : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
          (CapCoordinates.split d (η : E (d + 1))).1) := by
        have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).1) =
            fun η : sphere (0 : E (d + 1)) 1 => (η : E (d + 1)).ofLp 0 := rfl
        rw [heq]; exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
      have hsnd_c : Continuous (fun η : sphere (0 : E (d + 1)) 1 =>
          (CapCoordinates.split d (η : E (d + 1))).2) := by
        have heq : (fun η : sphere (0 : E (d + 1)) 1 => (CapCoordinates.split d (η : E (d + 1))).2) =
            fun η : sphere (0 : E (d + 1)) 1 =>
              WithLp.toLp 2 (fun i : Fin d => (η : E (d + 1)).ofLp i.succ) := by ext η i; rfl
        rw [heq]; exact (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i =>
            ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)
      have hPm : MeasurableSet P := by
        change MeasurableSet ({η : sphere (0 : E (d + 1)) 1 |
            (0 : ℝ) < (CapCoordinates.split d (η : E (d + 1))).1} ∩
          (fun η : sphere (0 : E (d + 1)) 1 =>
            (CapCoordinates.split d (η : E (d + 1))).2) ⁻¹' closedBall (0 : E d) δ)
        exact (measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ))
          hfst_c.measurable).inter
          ((measurableSet_closedBall : MeasurableSet (closedBall (0 : E d) δ)).preimage
            hsnd_c.measurable)
      exact (hF₀_meas.comp (hsnd_c.measurable.const_smul ε⁻¹)).indicator hPm
    have hf_ε_int : Integrable f_ε σ := by
      refine ⟨hf_ε_meas.aestronglyMeasurable, ?_⟩
      have hle_1p : ∀ η, ‖f_ε η‖ₑ ≤ 1 + ‖f_ε η‖ₑ ^ p := fun η => by
        rcases le_or_gt ‖f_ε η‖ₑ 1 with h1 | h1
        · exact h1.trans le_self_add
        · exact (ENNReal.rpow_one ‖f_ε η‖ₑ ▸
            ENNReal.rpow_le_rpow_of_exponent_le h1.le hp).trans le_add_self
      calc
        (∫⁻ η, ‖f_ε η‖ₑ ∂σ) ≤ ∫⁻ η, (1 + ‖f_ε η‖ₑ ^ p) ∂σ := lintegral_mono hle_1p
        _ = σ univ + ∫⁻ η, ‖f_ε η‖ₑ ^ p ∂σ := by
            rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨measure_lt_top σ univ,
             hf_ε_Lp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
               (lt_top_iff_ne_top.mpr (hLp_eq.trans_ne hF_Lp)))⟩
    let κ₁ := (1 + 4 * δ) ^ d * (1 + 2 * δ) ^ d / (1 - 2 * δ) ^ (d + 1)
    have hκ₁_pos : 0 < κ₁ := div_pos (by positivity) (pow_pos (by linarith) _)
    have hpt := chart_truncated_maximal_le hd hR hδ0 hδ F₀ hF₀_meas
    let h_w : E d → ℝ≥0∞ := (closedBall (0 : E d) (ε * R)).indicator
      (fun w => (euclideanTruncatedMaximal d R (fun y => ‖F₀ y‖ₑ) (ε⁻¹ • w)) ^ p)
    have hhw_meas : Measurable h_w :=
      (((htrunc_meas R).comp (measurable_id.const_smul ε⁻¹)).pow_const p).indicator
        measurableSet_closedBall
    have hrescale_lhs : ENNReal.ofReal (ε ^ d) * (∫⁻ x, g_seq N x ∂volume) =
        ∫⁻ w in closedBall (0 : E d) δ, h_w w ∂volume := by
      have hsub_εR : closedBall (0 : E d) (ε * R) ⊆ closedBall (0 : E d) δ := by
        apply closedBall_subset_closedBall
        dsimp [ε]
        have : (δ / (4 * R)) * R = δ / 4 := by field_simp [hR.ne']
        linarith
      have hrestr : (∫⁻ w in closedBall (0 : E d) δ, h_w w ∂volume) = ∫⁻ w, h_w w ∂volume := by
        rw [← lintegral_indicator measurableSet_closedBall]
        congr 1; ext w
        by_cases hw : w ∈ closedBall (0 : E d) (ε * R)
        · simp [h_w, hw, hsub_εR hw]
        · simp [h_w, hw]
      rw [hrestr]
      have h1 := lintegral_map hhw_meas hf_smul (μ := (volume : Measure (E d)))
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
      have hcomp : ∀ x : E d, h_w (f_smul x) = g_seq N x := fun x => by
        dsimp [h_w, g_seq, f_smul]
        have hmem_iff : ε • x ∈ closedBall (0 : E d) (ε * R) ↔ x ∈ closedBall (0 : E d) R := by
          rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg hε_pos.le, mul_le_mul_iff_of_pos_left hε_pos]
        by_cases hx : x ∈ closedBall (0 : E d) R
        · have hx' : ε • x ∈ closedBall (0 : E d) (ε * R) := hmem_iff.mpr hx
          change (closedBall (0 : E d) (ε * R)).indicator _ (ε • x) = _
          rw [indicator_of_mem hx', indicator_of_mem hx, inv_smul_smul₀ hε_pos.ne']
        · have hx' : ε • x ∉ closedBall (0 : E d) (ε * R) := fun hh => hx (hmem_iff.mp hh)
          change (closedBall (0 : E d) (ε * R)).indicator _ (ε • x) = _
          rw [indicator_of_notMem hx', indicator_of_notMem hx]
      simp_rw [hcomp] at h1
      have hp_pos : 0 < ε ^ d := pow_pos hε_pos d
      rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hp_pos.le, mul_inv_cancel₀ hp_pos.ne',
        ENNReal.ofReal_one, one_mul]
    obtain ⟨_, _, hhw_lo⟩ := graphPatch_lintegral_sandwich hd hδ0.le hδ h_w hhw_meas
    have hhw_univ := hhw_lo univ MeasurableSet.univ
    have hW_univ : {w ∈ closedBall (0 : E d) δ | totalGraphDirection d w ∈ (univ : Set _)} =
        closedBall (0 : E d) δ := by ext w; simp
    rw [hW_univ, setLIntegral_univ, ← hrescale_lhs] at hhw_univ
    have hpt_patch : ∀ η : sphere (0 : E (d + 1)) 1,
        P.indicator (fun η => h_w (CapCoordinates.split d (η : E (d + 1))).2) η ≤
          ENNReal.ofReal (κ₁ ^ p) * (SphericalMaximal.chordalCapMaximal (d + 1) f_ε η) ^ p := by
      intro η
      by_cases hη : η ∈ P
      · rw [indicator_of_mem hη]
        let w := (CapCoordinates.split d (η : E (d + 1))).2
        by_cases hw_εR : w ∈ closedBall (0 : E d) (ε * R)
        · dsimp [h_w]
          rw [indicator_of_mem hw_εR]
          let x := ε⁻¹ • w
          have hxR : x ∈ closedBall (0 : E d) R := by
            rw [mem_closedBall_zero_iff] at hw_εR ⊢
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le), inv_mul_le_iff₀ hε_pos]
            exact hw_εR
          have hεx : ε • x = w := smul_inv_smul₀ hε_pos.ne' w
          have hdir_η : totalGraphDirection d (ε • x) = η := by
            rw [hεx]
            have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hη.2).trans (by linarith)
            rw [totalGraphDirection_eq hw1]
            apply Subtype.ext
            apply (CapCoordinates.split d).injective
            apply Prod.ext
            · change Real.sqrt (1 - ‖w‖ ^ 2) = (CapCoordinates.split d (η : E (d + 1))).1
              have hsq : (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 + ‖w‖ ^ 2 = 1 := by
                rw [← CapCoordinates.split_norm, ConeSurface.unit_norm]; ring
              have : 1 - ‖w‖ ^ 2 = (CapCoordinates.split d (η : E (d + 1))).1 ^ 2 := by linarith
              rw [this, Real.sqrt_sq hη.1.le]
            · exact orthogonalGraphVec_split_snd d w
          have hle_pt := hpt x hxR
          rw [hdir_η] at hle_pt
          calc
            (euclideanTruncatedMaximal d R (fun y => ‖F₀ y‖ₑ) x) ^ p
              ≤ (ENNReal.ofReal κ₁ * SphericalMaximal.chordalCapMaximal (d + 1) f_ε η) ^ p :=
                ENNReal.rpow_le_rpow hle_pt hp0.le
            _ = ENNReal.ofReal (κ₁ ^ p) * (SphericalMaximal.chordalCapMaximal (d + 1) f_ε η) ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hκ₁_pos]
        · dsimp [h_w]; rw [indicator_of_notMem hw_εR]; exact zero_le
      · rw [indicator_of_notMem hη]; exact zero_le
    have hcomb_sph : ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d) * (∫⁻ x, g_seq N x ∂volume) ≤
        ENNReal.ofReal (κ₁ ^ p * C ^ p * ((1 + 4 * δ) ^ d * ε ^ d)) *
          ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), mul_assoc]
      calc
        _ ≤ ∫⁻ η, P.indicator (fun η => h_w (CapCoordinates.split d (η : E (d + 1))).2) η ∂σ := hhw_univ
        _ ≤ ∫⁻ η, ENNReal.ofReal (κ₁ ^ p) *
              (SphericalMaximal.chordalCapMaximal (d + 1) f_ε η) ^ p ∂σ := lintegral_mono hpt_patch
        _ = ENNReal.ofReal (κ₁ ^ p) *
              ∫⁻ η, (SphericalMaximal.chordalCapMaximal (d + 1) f_ε η) ^ p ∂σ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (κ₁ ^ p) * (ENNReal.ofReal (C ^ p) * ∫⁻ η, ‖f_ε η‖ₑ ^ p ∂σ) :=
            mul_le_mul_of_nonneg_left (hSph_Lp f_ε hf_ε_int) zero_le
        _ ≤ ENNReal.ofReal (κ₁ ^ p) * (ENNReal.ofReal (C ^ p) *
              (ENNReal.ofReal ((1 + 4 * δ) ^ d * ε ^ d) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf_ε_Lp zero_le) zero_le
        _ = ENNReal.ofReal (κ₁ ^ p * C ^ p * ((1 + 4 * δ) ^ d * ε ^ d)) *
              ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
            have hκp : 0 ≤ κ₁ ^ p := Real.rpow_nonneg hκ₁_pos.le p
            have hCp : 0 ≤ C ^ p := Real.rpow_nonneg hC p
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hκp,
              ← ENNReal.ofReal_mul (mul_nonneg hκp hCp)]
    have hlo_pos : 0 < (1 - 2 * δ) ^ (d + 1) * ε ^ d :=
      mul_pos (pow_pos (by linarith) _) (pow_pos hε_pos d)
    calc
      (∫⁻ x, g_seq N x ∂volume)
        = (ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d))⁻¹ *
            (ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d) * ∫⁻ x, g_seq N x ∂volume) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlo_pos).ne'
                ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal ((1 - 2 * δ) ^ (d + 1) * ε ^ d))⁻¹ *
            (ENNReal.ofReal (κ₁ ^ p * C ^ p * ((1 + 4 * δ) ^ d * ε ^ d)) *
              ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume) :=
            mul_le_mul_of_nonneg_left hcomb_sph zero_le
      _ = ENNReal.ofReal (Ψ_factor δ * C ^ p) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume := by
            rw [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_inv_of_pos hlo_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hlo_pos.le)]
            apply congrArg ENNReal.ofReal
            dsimp [Ψ_factor, κ₁, δ]
            have h12 : (1 - 2 * δ_fn k) ^ (d + 1) ≠ 0 := (pow_pos (by dsimp [δ] at hδ; linarith) _).ne'
            have hεd : ε ^ d ≠ 0 := (pow_pos hε_pos d).ne'
            field_simp [h12, hεd]
  have htend_δ : Tendsto δ_fn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htend_Ψ : Tendsto (fun k : ℕ => Ψ_factor (δ_fn k)) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun k => (1 + 4 * δ_fn k) ^ d) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (htend_δ.const_mul 4)).pow d)
    have ht2 : Tendsto (fun k => (1 + 2 * δ_fn k) ^ d) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (htend_δ.const_mul 2)).pow d)
    have ht3 : Tendsto (fun k => (1 - 2 * δ_fn k) ^ (d + 1)) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (htend_δ.const_mul 2)).pow (d + 1))
    have ht_quot := (ht1.mul ht2).div ht3 (by norm_num)
    have ht_rpow : Tendsto
        (fun k => ((1 + 4 * δ_fn k) ^ d * (1 + 2 * δ_fn k) ^ d / (1 - 2 * δ_fn k) ^ (d + 1)) ^ p)
        atTop (𝓝 1) := by
      have hr := ht_quot.rpow (tendsto_const_nhds (x := p)) (Or.inl (by norm_num))
      rw [show ((1 : ℝ) * 1 / 1) ^ p = 1 by norm_num] at hr
      exact hr.congr (fun _ => rfl)
    have hcomb := (ht_rpow.mul ht1).div ht3 (by norm_num)
    rw [show ((1 : ℝ) * 1 / 1) = 1 by norm_num] at hcomb
    exact hcomb.congr (fun _ => rfl)
  have htend_rhs : Tendsto
      (fun k : ℕ => ENNReal.ofReal (Ψ_factor (δ_fn k) * C ^ p) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume)
      atTop (𝓝 (ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖F₀ x‖ₑ ^ p ∂volume)) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (by simpa using htend_Ψ.mul_const (C ^ p)))
      (Or.inr (hLp_eq.trans_ne hF_Lp))
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
    (Eventually.of_forall hbound_k)
  rwa [hLp_eq] at hlim

/-- Euclidean heat maximal operator on `ℝ^d`. -/
def euclideanHeatMaximal (d : ℕ) (F : E d → ℂ) (x : E d) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 < t,
    ‖∫ y : E d,
      (((4 * π * t) ^ (-((d : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * F y
        ∂(volume : Measure (E d))‖ₑ

/-- Explicit short-time tangent-hyperplane blowup `Prop` hypothesis for the heat semigroup on
`S^d` (`d ≥ 1`). -/
def SphericalEuclideanHeatBlowup (d : ℕ) (hd : 1 ≤ d) : Prop :=
  ∀ (F : E d → ℂ), Integrable F (volume : Measure (E d)) →
    ∀ (lam η : ℝ), 0 < lam → 0 < η →
      ∃ (ε : ℝ) (f_ε : sphere (0 : E (d + 1)) 1 → ℂ),
        0 < ε ∧
        Integrable f_ε ((volume : Measure (E (d + 1))).toSphere) ∧
        (∫⁻ y, ‖f_ε y‖ₑ ∂(volume : Measure (E (d + 1))).toSphere) ≤
          ENNReal.ofReal ((1 + η) * ε ^ d) * ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)) ∧
        ENNReal.ofReal ((1 - η) * ε ^ d) *
            volume {x : E d | ENNReal.ofReal lam < euclideanHeatMaximal d F x} ≤
          ((volume : Measure (E (d + 1))).toSphere)
            {z : sphere (0 : E (d + 1)) 1 |
              ENNReal.ofReal ((1 - η) * lam) <
                SphericalMaximal.sphericalHeatMaximal (by omega : 2 ≤ d + 1) f_ε z}

/-- **Short-Time Heat Maximal Weak-`(1, 1)` Transfer (`euclidean_heat_weakL1_le_spherical_of_blowup`):**
Under `SphericalEuclideanHeatBlowup d hd` (`d ≥ 1`), any weak-`(1, 1)` bound `M` for
`sphericalHeatMaximal` on `S^d` transfers with constant `1` to `euclideanHeatMaximal d` on `ℝ^d`. -/
theorem euclidean_heat_weakL1_le_spherical_of_blowup {d : ℕ} (hd : 1 ≤ d)
    (hBlowup : SphericalEuclideanHeatBlowup d hd) {M : ℝ≥0∞}
    (hSph : ∀ f : sphere (0 : E (d + 1)) 1 → ℂ,
      Integrable f ((volume : Measure (E (d + 1))).toSphere) →
      SphericalMaximal.weakL1 ((volume : Measure (E (d + 1))).toSphere)
        (SphericalMaximal.sphericalHeatMaximal (by omega : 2 ≤ d + 1) f) ≤
        M * ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E (d + 1))).toSphere)
    (F : E d → ℂ) (hF : Integrable F (volume : Measure (E d))) :
    SphericalMaximal.weakL1 (volume : Measure (E d)) (euclideanHeatMaximal d F) ≤
      M * ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)) := by
  by_cases hF0 : (∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d))) = 0
  · have hae0 : F =ᵐ[volume] 0 := by
      have hn0 : (fun x => ‖F x‖ₑ) =ᵐ[volume] 0 := (lintegral_eq_zero_iff' hF.1.eNorm).mp hF0
      filter_upwards [hn0] with x hx using eNorm_eq_zero.mp hx
    have hmax0 : ∀ x : E d, euclideanHeatMaximal d F x = 0 := fun x => by
      unfold euclideanHeatMaximal
      simp only [ENNReal.iSup_eq_zero]
      intro t _
      have hint0 : (∫ y : E d,
          (((4 * π * t) ^ (-((d : ℝ) / 2)) * rexp (-‖x - y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) * F y
            ∂volume) = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun y hy => by simp [hy])
      rw [hint0]
      simp
    unfold SphericalMaximal.weakL1
    simp [hmax0]
  by_cases hM_top : M = ⊤
  · rw [hM_top, ENNReal.top_mul hF0]; exact le_top
  let C : ℝ := M.toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hM_eq : M = ENNReal.ofReal C := (ENNReal.ofReal_toReal hM_top).symm
  unfold SphericalMaximal.weakL1
  apply iSup₂_le
  intro lam hlam
  let η_fn : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1))
  have hbound_k : ∀ k : ℕ,
      ENNReal.ofReal lam * volume {x : E d | ENNReal.ofReal lam < euclideanHeatMaximal d F x} ≤
        ENNReal.ofReal (((1 + η_fn k) / (1 - η_fn k) ^ 2) * C) *
          ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)) := by
    intro k
    let η := η_fn k
    have hη_pos : 0 < η := by dsimp [η, η_fn]; positivity
    have hη_le : η ≤ 1 / 4 := by
      dsimp [η, η_fn]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1η_pos : 0 < 1 - η := by linarith
    obtain ⟨ε, f_ε, hε_pos, hf_int, hf_L1, hvol_le⟩ := hBlowup F hF lam η hlam hη_pos
    let lam' := (1 - η) * lam
    have hlam'_pos : 0 < lam' := mul_pos h1η_pos hlam
    have hweak := (le_iSup₂_of_le lam' hlam'_pos le_rfl).trans (hSph f_ε hf_int)
    rw [hM_eq] at hweak
    have hcomb := (mul_le_mul_of_nonneg_left hvol_le zero_le).trans
      (hweak.trans (mul_le_mul_of_nonneg_left hf_L1 zero_le))
    have hden_pos : 0 < (1 - η) ^ 2 * ε ^ d := mul_pos (sq_pos_of_pos h1η_pos) (pow_pos hε_pos d)
    have hlhs : ENNReal.ofReal lam *
        volume {x : E d | ENNReal.ofReal lam < euclideanHeatMaximal d F x} =
        (ENNReal.ofReal ((1 - η) ^ 2 * ε ^ d))⁻¹ *
          (ENNReal.ofReal lam' * (ENNReal.ofReal ((1 - η) * ε ^ d) *
            volume {x : E d | ENNReal.ofReal lam < euclideanHeatMaximal d F x})) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hden_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hden_pos.le) hlam'_pos.le)]
      congr 1
      apply congrArg ENNReal.ofReal
      dsimp [lam']
      have h1 : 1 - η ≠ 0 := h1η_pos.ne'
      have h2 : ε ^ d ≠ 0 := (pow_pos hε_pos d).ne'
      field_simp [h1, h2]
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_left hcomb zero_le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hden_pos.le) hC_nn)]
    congr 1
    apply congrArg ENNReal.ofReal
    change (((1 - η) ^ 2 * ε ^ d)⁻¹ * C) * ((1 + η) * ε ^ d) = ((1 + η) / (1 - η) ^ 2) * C
    have h1 : (1 - η) ^ 2 ≠ 0 := (sq_pos_of_pos h1η_pos).ne'
    have h2 : ε ^ d ≠ 0 := (pow_pos hε_pos d).ne'
    field_simp [h1, h2]
  have htend_η : Tendsto η_fn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htend_fac : Tendsto (fun k : ℕ => ((1 + η_fn k) / (1 - η_fn k) ^ 2) * C) atTop (𝓝 C) := by
    have hnum : Tendsto (fun k => 1 + η_fn k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add htend_η
    have hden : Tendsto (fun k => (1 - η_fn k) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_η).pow 2
    have hcomb := (hnum.div hden (by norm_num)).mul_const C
    rw [show ((1 : ℝ) / 1) * C = C by ring] at hcomb
    exact hcomb.congr (fun _ => rfl)
  have htend_rhs : Tendsto
      (fun k : ℕ => ENNReal.ofReal (((1 + η_fn k) / (1 - η_fn k) ^ 2) * C) *
        ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)))
      atTop (𝓝 (ENNReal.ofReal C * ∫⁻ x, ‖F x‖ₑ ∂(volume : Measure (E d)))) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend_fac) (Or.inr hF.2.ne)
  rw [hM_eq]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hbound_k)

end TangentPlaneTransfer
