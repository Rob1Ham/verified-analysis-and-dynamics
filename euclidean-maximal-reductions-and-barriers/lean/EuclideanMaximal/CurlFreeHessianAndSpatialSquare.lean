/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Curl-Free Spatial Hessian Null Lagrangian, Miranda–Nirenberg Constant `9` (`& 1D 9/π²`), and Sub-`Λ` Spatial Square Function

This file formalizes the curl-free spatial Hessian null-Lagrangian structure, the all-dimension
Miranda–Nirenberg inequality with dimension-free constant `9`, the sharp one-dimensional Sz.-Nagy
constant `9 / π²`, and the sub-`Λ` vertical spatial square function bound `≤ Λ m`:

1. **Pointwise `C³` curl-free Hessian null-Lagrangian identity & rank-1 Hessian vanishing:**
   For every `ψ ∈ C³(ℝⁿ)` (`all n ≥ 0`), `(Δψ)² - |D²ψ|_{HS}² = div((Δψ)∇ψ - (D²ψ)∇ψ)` pointwise
   everywhere on `ℝⁿ`, with identical cancellation of all third-order partial derivatives; on every
   symmetric rank-1 Hessian `M = τ v ⊗ v`, all weighted null-Lagrangian brackets vanish identically.
2. **Global `C¹_c(ℝⁿ)` divergence vanishing & `C³_c(ℝⁿ)` curl-free `L²` isometric identity:**
   Unconditional proof on `EuclideanSpace ℝ (Fin n)` via `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`
   and `PiLp.volume_preserving_toLp` that `∫ div F = 0` for every compactly supported `C¹` vector
   field `F`, hence `∫ |D²ψ|_{HS}² = ∫ (Δψ)²` for every `ψ ∈ C³_c(ℝⁿ)`.
3. **All-dimension Miranda–Nirenberg inequality with dimension-free constant `9`:**
   Unconditional proof for all `n ≥ 0` and all `ψ ∈ C³_c(ℝⁿ)` (`|ψ| ≤ B`) — plus an abstract
   measure-space version under explicit integration-by-parts hypotheses — that
   `∫ ‖∇ψ‖⁴ ≤ 9 B² ∫ (Δψ)²`.
4. **Exact 1D sharp Sz.-Nagy constant `9 / π²`:**
   Decimal sandwich `0.91189 < 9 / π² < 0.91190 < 1`, exact single-lobe proof of
   `∫_a^b (f')⁴ ≤ (9 / π²) B² ∫_a^b (f'')²` via the closed-form Beta/arcsin primitive
   `G_unit(r) = r √(1 - r²) + arcsin r`, and exact algebraic saturation on the Sz.-Nagy soliton.
5. **Sub-`Λ` vertical spatial square function bound `≤ Λ m` (`and ≤ (1/2) κ m` obstacle trace):**
   `C^{1,1}` Stampacchia primitive `Θ_Λ(s)` (`Θ_Λ'(s) = min (max s 0) Λ`, `0 ≤ Θ_Λ(s) ≤ Λ s`),
   obstacle trace bound `(1/2) ∫ μ² ≤ (1/2) κ m`, and parabolic sub-`Λ` spatial square function
   bound `G_spat^{(≤ Λ)} ≤ Λ m` (`≤ 2 κ m` at `Λ = 2 κ`).
-/
import EuclideanMaximal.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set MeasureTheory Real Filter
open scoped BigOperators Topology Interval

namespace EuclideanMaximal

/-! ## 1. Pointwise `C³` Curl-Free Spatial Hessian Null-Lagrangian Identity & Rank-1 Vanishing -/

/-- Standard `i`-th coordinate basis vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidBasisVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- **Pointwise `C³` Curl-Free Spatial Hessian Null-Lagrangian Identity (`All n ≥ 0`):**
For every `ψ: EuclideanSpace ℝ (Fin n) → ℝ` with `ContDiff ℝ 3 ψ` and every `y ∈ ℝⁿ`, setting
`g j x = fderiv ℝ ψ x (e_j)`, `H i j x = fderiv ℝ (g j) x (e_i)`, `lap x = ∑ k, H k k x`,
`hsSq x = ∑ i, ∑ j, (H i j x)²`, and `V i x = lap x * g i x - ∑ j, H i j x * g j x`, all third-order
derivatives cancel identically and `∑ i, fderiv ℝ (V i) y (e_i) = (lap y)² - hsSq y`. -/
theorem curl_free_hessian_null_lagrangian_pointwise {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (y : EuclideanSpace ℝ (Fin n)) :
    let e := @euclidBasisVec n
    let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => fderiv ℝ ψ x (e j)
    let H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x => fderiv ℝ (g j) x (e i)
    let lap : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ k : Fin n, H k k x
    let hsSq : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, (H i j x) ^ 2
    let V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i x => lap x * g i x - ∑ j : Fin n, H i j x * g j x
    (∑ i : Fin n, fderiv ℝ (V i) y (e i)) = (lap y) ^ 2 - hsSq y := by
  intro e g H lap hsSq V
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hfd_ψ2 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.fderiv_right (m := 2) (by norm_num)
  have hg_cd2 : ∀ j : Fin n, ContDiff ℝ 2 (g j) :=
    fun j => hfd_ψ2.clm_apply contDiff_const
  have hg_diff : ∀ j : Fin n, ∀ x, DifferentiableAt ℝ (g j) x :=
    fun j x => (hg_cd2 j).contDiffAt.differentiableAt (by norm_num)
  have hH_cd1 : ∀ i j : Fin n, ContDiff ℝ 1 (H i j) := fun i j =>
    ((hg_cd2 j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hH_diff : ∀ i j : Fin n, ∀ x, DifferentiableAt ℝ (H i j) x :=
    fun i j x => (hH_cd1 i j).contDiffAt.differentiableAt one_ne_zero
  have hlap_diff : DifferentiableAt ℝ lap y := by
    dsimp [lap]
    fun_prop
  -- Symmetry of second partials `H i j x = H j i x` for all `x`
  have hH_symm : ∀ i j : Fin n, ∀ x, H i j x = H j i x := by
    intro i j x
    have hfd_g : ∀ k : Fin n, fderiv ℝ (g k) x =
        (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ ψ) x) := by
      intro k
      have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
        (hfd_ψ2.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
      exact (((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt).comp x h1).fderiv
    dsimp only [H]
    rw [hfd_g j, hfd_g i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
    exact (hψ2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e i) (e j)
  -- Symmetry of third partials `fderiv ℝ (H k k) y (e i) = fderiv ℝ (H i k) y (e k)`?
  -- Better: `H k k = fun x => fderiv ℝ (g k) x (e k)` and `H i k = fun x => fderiv ℝ (g k) x (e i)`,
  -- so `IsSymmSndFDerivAt ℝ (g k) y` directly gives `fderiv ℝ (H k k) y (e i) = fderiv ℝ (H i k) y (e k)`!
  -- And since `H k i = H i k` (`funext` by `hH_symm`), `fderiv ℝ (H k i) y (e k) = fderiv ℝ (H i k) y (e k)`!
  have h3_symm : ∀ k i : Fin n, fderiv ℝ (H k k) y (e i) = fderiv ℝ (H k i) y (e k) := by
    intro k i
    have hfun_eq : H k i = H i k := funext fun x => hH_symm k i x
    rw [hfun_eq]
    have hfd_H : ∀ m : Fin n, fderiv ℝ (H m k) y =
        (ContinuousLinearMap.apply ℝ ℝ (e m)).comp (fderiv ℝ (fderiv ℝ (g k)) y) := by
      intro m
      have h1 : HasFDerivAt (fderiv ℝ (g k)) (fderiv ℝ (fderiv ℝ (g k)) y) y :=
        (((hg_cd2 k).fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt
          one_ne_zero).hasFDerivAt
      exact (((ContinuousLinearMap.apply ℝ ℝ (e m)).hasFDerivAt).comp y h1).fderiv
    rw [hfd_H k, hfd_H i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
    exact ((hg_cd2 k).contDiffAt.isSymmSndFDerivAt (by simp)).eq (e i) (e k)
  -- Compute `fderiv ℝ (V i) y (e i)` for each `i: Fin n`
  have hVi_deriv : ∀ i : Fin n,
      fderiv ℝ (V i) y (e i) =
        ((∑ k : Fin n, fderiv ℝ (H k k) y (e i)) * g i y + lap y * H i i y) -
        ∑ j : Fin n, (fderiv ℝ (H i j) y (e i) * g j y + (H i j y) ^ 2) := by
    intro i
    have hterm1 : HasFDerivAt (fun x => lap x * g i x)
        (lap y • fderiv ℝ (g i) y + g i y • fderiv ℝ lap y) y :=
      hlap_diff.hasFDerivAt.mul (hg_diff i y).hasFDerivAt
    have hlap_fd : fderiv ℝ lap y (e i) = ∑ k : Fin n, fderiv ℝ (H k k) y (e i) := by
      have hl : HasFDerivAt lap (∑ k : Fin n, fderiv ℝ (H k k) y) y :=
        HasFDerivAt.fun_sum fun k _ => (hH_diff k k y).hasFDerivAt
      rw [hl.fderiv, ContinuousLinearMap.sum_apply]
    have hsum2 : HasFDerivAt (fun x => ∑ j : Fin n, H i j x * g j x)
        (∑ j : Fin n, (H i j y • fderiv ℝ (g j) y + g j y • fderiv ℝ (H i j) y)) y :=
      HasFDerivAt.fun_sum fun j _ => (hH_diff i j y).hasFDerivAt.mul (hg_diff j y).hasFDerivAt
    have hVi : HasFDerivAt (V i)
        ((lap y • fderiv ℝ (g i) y + g i y • fderiv ℝ lap y) -
          ∑ j : Fin n, (H i j y • fderiv ℝ (g j) y + g j y • fderiv ℝ (H i j) y)) y :=
      hterm1.sub hsum2
    rw [hVi.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, hlap_fd]
    congr 1
    · change lap y * H i i y + g i y * (∑ k : Fin n, fderiv ℝ (H k k) y (e i)) = _
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      change H i j y * H i j y + g j y * fderiv ℝ (H i j) y (e i) = _
      ring
  simp_rw [hVi_deriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Cancel the two third-order sums
  have hcancel_3rd :
      (∑ i : Fin n, (∑ k : Fin n, fderiv ℝ (H k k) y (e i)) * g i y) =
      ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (H i j) y (e i) * g j y := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h3_symm k i]
  have hdiag_lap : ∑ i : Fin n, lap y * H i i y = (lap y) ^ 2 := by
    rw [← Finset.mul_sum]; dsimp [lap]; ring
  rw [hcancel_3rd, hdiag_lap]
  dsimp [hsSq]
  ring

/-- **Identical Vanishing of All Weighted Null-Lagrangian Brackets on Rank-1 Hessians:**
For every dimension `n`, vector `v: Fin n → ℝ`, and scalar `τ: ℝ`, setting `M i j = τ * v i * v j`,
`G = ∑ i, (v i)²`, and `T = ∑ i, M i i`, all three brackets of the `(Φ, G)`-weighted null Lagrangian
vanish identically: `T² - ∑_{i,j} M_{ij}² = 0`, `T G - ∑_{i,j} v_i M_{ij} v_j = 0`, and
`T (∑_{i,j} v_i M_{ij} v_j) - ∑_i (∑_j M_{ij} v_j)² = 0`. -/
theorem rank_one_hessian_null_lagrangian_vanishing {n : ℕ} (v : Fin n → ℝ) (τ : ℝ) :
    let M : Fin n → Fin n → ℝ := fun i j => τ * v i * v j
    let G : ℝ := ∑ i : Fin n, (v i) ^ 2
    let T : ℝ := ∑ i : Fin n, M i i
    (T ^ 2 - ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = 0) ∧
    (T * G - ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j = 0) ∧
    (T * (∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j) -
      ∑ i : Fin n, (∑ j : Fin n, M i j * v j) ^ 2 = 0) := by
  intro M G T
  have hT : T = τ * G := by
    dsimp [T, M, G]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hHS : (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) = τ ^ 2 * G ^ 2 := by
    dsimp [M, G]
    have h1 : ∀ i : Fin n, (∑ j : Fin n, (τ * v i * v j) ^ 2) = τ ^ 2 * (v i) ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by
      intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hquad : (∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j) = τ * G ^ 2 := by
    dsimp [M, G]
    have h1 : ∀ i : Fin n, (∑ j : Fin n, v i * (τ * v i * v j) * v j) =
        τ * (v i) ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by
      intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hMv : (∑ i : Fin n, (∑ j : Fin n, M i j * v j) ^ 2) = τ ^ 2 * G ^ 3 := by
    dsimp [M, G]
    have h1 : ∀ i : Fin n, (∑ j : Fin n, (τ * v i * v j) * v j) =
        τ * v i * ∑ j : Fin n, (v j) ^ 2 := by
      intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    have h2 : ∀ i : Fin n, (τ * v i * ∑ j : Fin n, (v j) ^ 2) ^ 2 =
        (v i) ^ 2 * (τ ^ 2 * (∑ j : Fin n, (v j) ^ 2) ^ 2) := fun i => by ring
    simp_rw [h2, ← Finset.sum_mul]
    ring
  rw [hT, hHS, hquad, hMv]
  exact ⟨by ring, by ring, by ring⟩

/-! ## 2. Global `C¹_c(ℝⁿ)` Divergence Vanishing & `C³_c(ℝⁿ)` Curl-Free `L²` Isometry -/

/-- **Unconditional Global Divergence Vanishing for Compactly Supported `C¹` Vector Fields on `ℝⁿ`:**
For any `n: ℕ` and `F: Fin n → EuclideanSpace ℝ (Fin n) → ℝ` satisfying `∀ i, ContDiff ℝ 1 (F i)`
and `∀ i, HasCompactSupport (F i)`, we have `∫ x, ∑ i, fderiv ℝ (F i) x (euclidBasisVec i) = 0`. -/
theorem integral_divergence_eq_zero_of_hasCompactSupport {n : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF_cd : ∀ i : Fin n, ContDiff ℝ 1 (F i))
    (hF_supp : ∀ i : Fin n, HasCompactSupport (F i)) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, fderiv ℝ (F i) x (euclidBasisVec i)) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    let eqv := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let L_inv : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      eqv.symm.toContinuousLinearMap
    have hLinv_toLp : ∀ u : Fin (m + 1) → ℝ, L_inv u = WithLp.toLp 2 u := fun _ => rfl
    have hLinv_single : ∀ i : Fin (m + 1), L_inv (Pi.single i 1) = euclidBasisVec i := by
      intro i; ext k; simp [L_inv, eqv, euclidBasisVec, Pi.single_apply]
    -- Choose box radius `R > 0` strictly enclosing `tsupport (F i)` for all `i`
    have hrad : ∀ i : Fin (m + 1), ∃ R_i : ℝ, 0 ≤ R_i ∧
        tsupport (F i) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R_i := by
      intro i
      obtain ⟨r, hr⟩ := (hF_supp i).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
      exact ⟨max 0 r, le_max_left 0 r, hr.trans (Metric.ball_subset_ball (le_max_right 0 r))⟩
    choose R_i hRi_nn hRi_sub using hrad
    let R : ℝ := 1 + ∑ i : Fin (m + 1), R_i i
    have hR_pos : 0 < R := by
      have : 0 ≤ ∑ i : Fin (m + 1), R_i i := Finset.sum_nonneg fun i _ => hRi_nn i
      dsimp [R]; linarith
    have hRi_lt : ∀ i : Fin (m + 1), R_i i < R - 1 / 2 := by
      intro i
      have hle : R_i i ≤ ∑ k : Fin (m + 1), R_i k :=
        Finset.single_le_sum (fun k _ => hRi_nn k) (Finset.mem_univ i)
      dsimp [R]; linarith
    -- Any `u` with some `|u j| ≥ R` lies outside every `tsupport (F i)`, so `F i = 0` & `fderiv (F i) = 0`!
    have hzero_outside : ∀ (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)), R ≤ |u j| →
        ∀ i : Fin (m + 1), F i (L_inv u) = 0 ∧ fderiv ℝ (F i) (L_inv u) = 0 := by
      intro u j huj i
      have hcoord_le : |u j| ≤ ‖L_inv u‖ := by
        simpa [hLinv_toLp] using PiLp.norm_apply_le (WithLp.toLp 2 u) j
      have hnorm_gt : R_i i < ‖L_inv u‖ := (hRi_lt i).trans (by linarith)
      have hnot_ball : L_inv u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (R_i i) := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        exact hnorm_gt.le
      have hnot_supp : L_inv u ∉ tsupport (F i) := fun hm => hnot_ball (hRi_sub i hm)
      have hval0 : F i (L_inv u) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
      have hev0 : F i =ᶠ[𝓝 (L_inv u)] 0 := by
        filter_upwards [isClosed_tsupport (F i) |>.isOpen_compl.mem_nhds hnot_supp] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact ⟨hval0, (hev0.fderiv_eq).trans (by simp)⟩
    -- Transfer integral from `EuclideanSpace ℝ (Fin (m + 1))` to `Fin (m + 1) → ℝ`
    let DF : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x => ∑ i : Fin (m + 1), fderiv ℝ (F i) x (euclidBasisVec i)
    have hmp := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) :=
      eqv.symm.toHomeomorph.measurableEmbedding
    have htrans : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), DF x =
        ∫ u : Fin (m + 1) → ℝ, DF (L_inv u) := by
      simpa [hLinv_toLp] using (hmp.integral_comp hemb DF).symm
    rw [htrans]
    -- Restrict integral over `Fin (m + 1) → ℝ` to the box `Icc a b` (`a = -R`, `b = R`)
    let a : Fin (m + 1) → ℝ := fun _ => -R
    let b : Fin (m + 1) → ℝ := fun _ => R
    have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
    have hsupp_box : Function.support (fun u => DF (L_inv u)) ⊆ Set.Icc a b := by
      intro u hu
      by_contra hnot
      have hex : ∃ j : Fin (m + 1), R < |u j| := by
        by_contra hall
        push_neg at hall
        apply hnot
        refine ⟨fun j => (abs_le.1 (hall j)).1, fun j => (abs_le.1 (hall j)).2⟩
      obtain ⟨j, hj⟩ := hex
      apply hu
      dsimp [DF]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(hzero_outside u j hj.le i).2, ContinuousLinearMap.zero_apply]
    have hint_restrict : ∫ u : Fin (m + 1) → ℝ, DF (L_inv u) =
        ∫ u in Set.Icc a b, DF (L_inv u) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        fun u hu => Function.notMem_support.1 (fun hs => hu (hsupp_box hs))]
    rw [hint_restrict]
    -- Apply `integral_divergence_of_hasFDerivAt_off_countable'` on `Icc a b`
    let f : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i u => F i (L_inv u)
    let f' : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
      fun i u => (fderiv ℝ (F i) (L_inv u)).comp L_inv
    have hf_cd : ∀ i, ContDiff ℝ 1 (f i) := fun i => (hF_cd i).comp L_inv.contDiff
    have hf_deriv : ∀ u : Fin (m + 1) → ℝ, ∀ i, HasFDerivAt (f i) (f' i u) u := fun u i =>
      (((hF_cd i).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp u L_inv.hasFDerivAt
    have hDF_eq : ∀ u : Fin (m + 1) → ℝ,
        DF (L_inv u) = ∑ i : Fin (m + 1), f' i u (Pi.single i 1) := by
      intro u; dsimp [DF, f']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hLinv_single i]
    simp_rw [hDF_eq]
    have hcont_each : ∀ i : Fin (m + 1),
        Continuous (fun u : Fin (m + 1) → ℝ => f' i u (Pi.single i 1)) := by
      intro i
      have hc1 : Continuous (fun u => fderiv ℝ (F i) (L_inv u)) :=
        ((hF_cd i).continuous_fderiv one_ne_zero).comp L_inv.continuous
      have hc2 := (ContinuousLinearMap.apply ℝ ℝ (euclidBasisVec i)).continuous.comp hc1
      convert hc2 using 1
      ext u
      simp [f', hLinv_single i]
    have hcont_div : Continuous (fun u : Fin (m + 1) → ℝ =>
        ∑ i : Fin (m + 1), f' i u (Pi.single i 1)) := by fun_prop
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab f f'
      ∅ Set.countable_empty
      (fun i => (hf_cd i).continuous.continuousOn)
      (fun u _ i => hf_deriv u i)
      (hcont_div.integrableOn_Icc)
    rw [hdiv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfront : ∀ y : Fin m → ℝ, f i (Fin.insertNth (α := fun _ => ℝ) i (b i) y) = 0 := by
      intro y
      have hcoord : |Fin.insertNth (α := fun _ => ℝ) i (b i) y i| = R := by
        simp [b, abs_of_pos hR_pos]
      exact (hzero_outside (Fin.insertNth (α := fun _ => ℝ) i (b i) y) i hcoord.ge i).1
    have hback : ∀ y : Fin m → ℝ, f i (Fin.insertNth (α := fun _ => ℝ) i (a i) y) = 0 := by
      intro y
      have hcoord : |Fin.insertNth (α := fun _ => ℝ) i (a i) y i| = R := by
        simp [a, abs_of_pos hR_pos]
      exact (hzero_outside (Fin.insertNth (α := fun _ => ℝ) i (a i) y) i hcoord.ge i).1
    simp [hfront, hback]

/-! ## 3. Unconditional All-Dimension `C³_c(ℝⁿ)` Miranda–Nirenberg Inequality (`Constant 9`) -/

/-- Elementary Bochner-integral Cauchy–Schwarz inequality `(∫ f g)² ≤ (∫ f²) * (∫ g²)` derived
directly from `0 ≤ ∫ (t * f - g)²` without requiring `Lp` seminorm instances. -/
theorem integral_mul_sq_le {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f g : Y → ℝ} (hf2 : Integrable (fun y => (f y) ^ 2) μ)
    (hg2 : Integrable (fun y => (g y) ^ 2) μ)
    (hfg : Integrable (fun y => f y * g y) μ) :
    (∫ y, f y * g y ∂μ) ^ 2 ≤ (∫ y, (f y) ^ 2 ∂μ) * (∫ y, (g y) ^ 2 ∂μ) := by
  set A := ∫ y, (f y) ^ 2 ∂μ
  set B := ∫ y, f y * g y ∂μ
  set C := ∫ y, (g y) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hint1 : Integrable (fun y => t ^ 2 * (f y) ^ 2 - 2 * t * (f y * g y)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have h1 : 0 ≤ ∫ y, (t * f y - g y) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have heq : (fun y => (t * f y - g y) ^ 2) =
        fun y => (t ^ 2 * (f y) ^ 2 - 2 * t * (f y * g y)) + (g y) ^ 2 := by
      ext y; ring
    rw [heq, integral_add hint1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    dsimp [A, B, C]
    linarith
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · -- If `A = 0`, evaluating `0 ≤ -2 B t + C` at `t = B * (C + 1)` forces `B = 0`
    have hB0 : B = 0 := by
      by_contra hne
      have hpos : 0 < B ^ 2 := sq_pos_of_ne_zero hne
      have hq := hquad (B * (C + 1) / B ^ 2 |> fun _ => (C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_sub] at hq
      have hsimp : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by field_simp [hne]; ring
      linarith
    rw [hB0, ← hA0]; simp
  · -- Evaluate at `t = B / A`: `A (B/A)² - 2 B (B/A) + C = C - B² / A ≥ 0`
    have hq := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hq
    linarith

/-- **Abstract Measure-Space Miranda–Nirenberg Inequality (`Constant 9`) Under Explicit IBP:**
On any measure space `(Y, μ)`, if `ψ`, `gradSq ≥ 0`, `lap`, `hsSq ≥ 0`, and `quadForm` satisfy:
1. `|ψ y| ≤ B` (`B ≥ 0`) and `|quadForm y| ≤ gradSq y * √(hsSq y)` pointwise,
2. `∫ hsSq = ∫ lap²` (`curl-free Hessian L² isometry`), and
3. `∫ gradSq² = - ∫ ψ * (gradSq * lap + 2 * quadForm)` (`cubic-gradient integration by parts`),
then `∫ gradSq² ≤ 9 * B² * ∫ lap²`. -/
theorem miranda_nirenberg_abstract_ibp {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (ψ gradSq lap hsSq quadForm : Y → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hψ_bd : ∀ y, |ψ y| ≤ B)
    (hgrad_nn : ∀ y, 0 ≤ gradSq y)
    (hhs_nn : ∀ y, 0 ≤ hsSq y)
    (hquad_bd : ∀ y, |quadForm y| ≤ gradSq y * Real.sqrt (hsSq y))
    (hint_g4 : Integrable (fun y => (gradSq y) ^ 2) μ)
    (hint_lap2 : Integrable (fun y => (lap y) ^ 2) μ)
    (hint_hs : Integrable hsSq μ)
    (hint_glap : Integrable (fun y => gradSq y * |lap y|) μ)
    (hint_ghs : Integrable (fun y => gradSq y * Real.sqrt (hsSq y)) μ)
    (hint_rhs : Integrable (fun y => ψ y * (gradSq y * lap y + 2 * quadForm y)) μ)
    (h_isom : ∫ y, hsSq y ∂μ = ∫ y, (lap y) ^ 2 ∂μ)
    (h_ibp : ∫ y, (gradSq y) ^ 2 ∂μ =
      - ∫ y, ψ y * (gradSq y * lap y + 2 * quadForm y) ∂μ) :
    ∫ y, (gradSq y) ^ 2 ∂μ ≤ 9 * B ^ 2 * ∫ y, (lap y) ^ 2 ∂μ := by
  set I₄ := ∫ y, (gradSq y) ^ 2 ∂μ
  set I₂ := ∫ y, (lap y) ^ 2 ∂μ
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ => sq_nonneg _
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ => sq_nonneg _
  have hpt : ∀ y, -(ψ y * (gradSq y * lap y + 2 * quadForm y)) ≤
      B * (gradSq y * |lap y| + 2 * (gradSq y * Real.sqrt (hsSq y))) := by
    intro y
    calc -(ψ y * (gradSq y * lap y + 2 * quadForm y))
        ≤ |ψ y * (gradSq y * lap y + 2 * quadForm y)| := neg_le_abs _
      _ = |ψ y| * |gradSq y * lap y + 2 * quadForm y| := abs_mul _ _
      _ ≤ B * (|gradSq y * lap y| + |2 * quadForm y|) := by
          refine mul_le_mul (hψ_bd y) (abs_add_le _ _) (abs_nonneg _) hB
      _ = B * (gradSq y * |lap y| + 2 * |quadForm y|) := by
          rw [abs_mul, abs_of_nonneg (hgrad_nn y), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ B * (gradSq y * |lap y| + 2 * (gradSq y * Real.sqrt (hsSq y))) := by
          gcongr; exact hquad_bd y
  have hI₄_le1 : I₄ ≤ B * ((∫ y, gradSq y * |lap y| ∂μ) +
      2 * (∫ y, gradSq y * Real.sqrt (hsSq y) ∂μ)) := by
    calc I₄ = ∫ y, -(ψ y * (gradSq y * lap y + 2 * quadForm y)) ∂μ := by
          rw [h_ibp, integral_neg]
      _ ≤ ∫ y, B * (gradSq y * |lap y| + 2 * (gradSq y * Real.sqrt (hsSq y))) ∂μ := by
          refine integral_mono hint_rhs.neg
            ((hint_glap.add (hint_ghs.const_mul 2)).const_mul B) hpt
      _ = B * ((∫ y, gradSq y * |lap y| ∂μ) +
            2 * (∫ y, gradSq y * Real.sqrt (hsSq y) ∂μ)) := by
          rw [integral_const_mul, integral_add hint_glap (hint_ghs.const_mul 2),
            integral_const_mul]
  -- Cauchy–Schwarz on both integrals
  have hcs1 : ∫ y, gradSq y * |lap y| ∂μ ≤ Real.sqrt I₄ * Real.sqrt I₂ := by
    have hsq := integral_mul_sq_le μ hint_g4 (by simpa [sq_abs] using hint_lap2) hint_glap
    simp only [sq_abs] at hsq
    rw [← Real.sqrt_mul hI₄_nn]
    exact Real.le_sqrt_of_sq_le hsq
  have hcs2 : ∫ y, gradSq y * Real.sqrt (hsSq y) ∂μ ≤ Real.sqrt I₄ * Real.sqrt I₂ := by
    have hsq_hs : (fun y => (Real.sqrt (hsSq y)) ^ 2) = hsSq :=
      funext fun y => Real.sq_sqrt (hhs_nn y)
    have hsq := integral_mul_sq_le μ hint_g4 (by rw [hsq_hs]; exact hint_hs) hint_ghs
    rw [hsq_hs, h_isom] at hsq
    rw [← Real.sqrt_mul hI₄_nn]
    exact Real.le_sqrt_of_sq_le hsq
  have hI₄_le2 : I₄ ≤ 3 * B * Real.sqrt I₄ * Real.sqrt I₂ := by
    calc I₄ ≤ B * (Real.sqrt I₄ * Real.sqrt I₂ + 2 * (Real.sqrt I₄ * Real.sqrt I₂)) := by
          refine hI₄_le1.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
      _ = 3 * B * Real.sqrt I₄ * Real.sqrt I₂ := by ring
  rcases hI₄_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hsqrt_pos : 0 < Real.sqrt I₄ := Real.sqrt_pos.2 hpos
    have hsqrt_le : Real.sqrt I₄ ≤ 3 * B * Real.sqrt I₂ := by
      have : Real.sqrt I₄ * Real.sqrt I₄ ≤ Real.sqrt I₄ * (3 * B * Real.sqrt I₂) := by
        rw [Real.mul_self_sqrt hI₄_nn]
        linarith
      exact le_of_mul_le_mul_left this hsqrt_pos
    calc I₄ = (Real.sqrt I₄) ^ 2 := (Real.sq_sqrt hI₄_nn).symm
      _ ≤ (3 * B * Real.sqrt I₂) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      _ = 9 * B ^ 2 * (Real.sqrt I₂) ^ 2 := by ring
      _ = 9 * B ^ 2 * I₂ := by rw [Real.sq_sqrt hI₂_nn]

/-- **Unconditional All-Dimension `C³_c(ℝⁿ)` Curl-Free `L²` Isometry & Miranda–Nirenberg Constant `9`:**
For every dimension `n ≥ 0`, every `ψ: EuclideanSpace ℝ (Fin n) → ℝ` with `ContDiff ℝ 3 ψ` and
`HasCompactSupport ψ`, and every `B ≥ 0` with `∀ x, |ψ x| ≤ B`:
1. `∫ x, ∑ i, ∑ j, (∂_i ∂_j ψ x)² = ∫ x, (Δψ x)²`, and
2. `∫ x, (∑ i, (∂_i ψ x)²)² ≤ 9 * B² * ∫ x, (Δψ x)²`. -/
theorem miranda_nirenberg_compact_support_le_nine {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ_cd : ContDiff ℝ 3 ψ) (hψ_supp : HasCompactSupport ψ)
    {B : ℝ} (hB : 0 ≤ B) (hψ_bd : ∀ x, |ψ x| ≤ B) :
    let e := @euclidBasisVec n
    let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => fderiv ℝ ψ x (e j)
    let H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x => fderiv ℝ (g j) x (e i)
    let gradSq : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, (g i x) ^ 2
    let lap : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ k : Fin n, H k k x
    let hsSq : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, (H i j x) ^ 2
    (∫ x, hsSq x = ∫ x, (lap x) ^ 2) ∧
    (∫ x, (gradSq x) ^ 2 ≤ 9 * B ^ 2 * ∫ x, (lap x) ^ 2) := by
  intro e g H gradSq lap hsSq
  -- Smoothness & compact support of derivatives
  have hfd_ψ2 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ_cd.fderiv_right (m := 2) (by norm_num)
  have hg_cd2 : ∀ j : Fin n, ContDiff ℝ 2 (g j) := fun j => hfd_ψ2.clm_apply contDiff_const
  have hg_cd1 : ∀ j : Fin n, ContDiff ℝ 1 (g j) := fun j => (hg_cd2 j).of_le (by norm_num)
  have hH_cd1 : ∀ i j : Fin n, ContDiff ℝ 1 (H i j) := fun i j =>
    ((hg_cd2 j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  -- Every `g j` and `H i j` vanishes outside `tsupport ψ`, hence has compact support!
  have hg_zero_out : ∀ x, x ∉ tsupport ψ → ∀ j : Fin n, g j x = 0 := by
    intro x hx j
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hx] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    dsimp [g]; rw [hev.fderiv_eq]; simp
  have hg_supp : ∀ j : Fin n, HasCompactSupport (g j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
      by_contra hnot; exact hx (hg_zero_out x hnot j)
  -- Step 1: Apply `integral_divergence_eq_zero_of_hasCompactSupport` to `V`
  let V : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x => lap x * g i x - ∑ j : Fin n, H i j x * g j x
  have hlap_cd1 : ContDiff ℝ 1 lap := ContDiff.sum fun k _ => hH_cd1 k k
  have hV_cd1 : ∀ i : Fin n, ContDiff ℝ 1 (V i) := fun i =>
    (hlap_cd1.mul (hg_cd1 i)).sub (ContDiff.sum fun j _ => (hH_cd1 i j).mul (hg_cd1 j))
  have hV_supp : ∀ i : Fin n, HasCompactSupport (V i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
      by_contra hnot
      have hg0 : ∀ j, g j x = 0 := hg_zero_out x hnot
      apply hx; dsimp [V]; simp [hg0]
  have hdivV := integral_divergence_eq_zero_of_hasCompactSupport V hV_cd1 hV_supp
  have hptV : (fun x => ∑ i : Fin n, fderiv ℝ (V i) x (e i)) =
      fun x => (lap x) ^ 2 - hsSq x :=
    funext fun x => curl_free_hessian_null_lagrangian_pointwise ψ hψ_cd x
  rw [hptV] at hdivV
  -- Integrability of continuous compactly supported functions
  have hH_zero_out : ∀ x, x ∉ tsupport ψ → ∀ i j : Fin n, H i j x = 0 := by
    intro x hx i j
    have hev : g j =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hx] with z hz
      exact hg_zero_out z hz j
    dsimp [H]; rw [hev.fderiv_eq]; simp
  have hint_of_cont : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous φ → (∀ x, x ∉ tsupport ψ → φ x = 0) → Integrable φ := fun φ hcont h0 =>
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
        by_contra hnot; exact hx (h0 x hnot))
  have hlap_cont : Continuous lap := hlap_cd1.continuous
  have hH_cont : ∀ i j : Fin n, Continuous (H i j) := fun i j => (hH_cd1 i j).continuous
  have hg_cont : ∀ i : Fin n, Continuous (g i) := fun i => (hg_cd1 i).continuous
  have hhs_cont : Continuous hsSq := by dsimp [hsSq]; fun_prop
  have hgrad_cont : Continuous gradSq := by dsimp [gradSq]; fun_prop
  have hint_lap2 : Integrable (fun x => (lap x) ^ 2) :=
    hint_of_cont _ (hlap_cont.pow 2) fun x hx => by
      dsimp [lap]; simp [hH_zero_out x hx]
  have hint_hs : Integrable hsSq :=
    hint_of_cont _ hhs_cont fun x hx => by
      dsimp [hsSq]; simp [hH_zero_out x hx]
  have h_isom : ∫ x, hsSq x = ∫ x, (lap x) ^ 2 := by
    rw [integral_sub hint_lap2 hint_hs, sub_eq_zero] at hdivV
    exact hdivV.symm
  -- Step 2: Apply `integral_divergence_eq_zero_of_hasCompactSupport` to `W i x = ψ x * (gradSq x * g i x)`
  let W : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => ψ x * (gradSq x * g i x)
  have hgrad_cd1 : ContDiff ℝ 1 gradSq :=
    ContDiff.sum fun k _ => (hg_cd1 k).pow 2
  have hW_cd1 : ∀ i : Fin n, ContDiff ℝ 1 (W i) := fun i =>
    (hψ_cd.of_le (by norm_num)).mul (hgrad_cd1.mul (hg_cd1 i))
  have hW_supp : ∀ i : Fin n, HasCompactSupport (W i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
      by_contra hnot
      apply hx; dsimp [W]; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hdivW := integral_divergence_eq_zero_of_hasCompactSupport W hW_cd1 hW_supp
  let quadForm : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ∑ i : Fin n, ∑ k : Fin n, g i x * H i k x * g k x
  have hptW : ∀ x, (∑ i : Fin n, fderiv ℝ (W i) x (e i)) =
      (gradSq x) ^ 2 + ψ x * (gradSq x * lap x + 2 * quadForm x) := by
    intro x
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
      (hψ_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hg_d : ∀ k : Fin n, HasFDerivAt (g k) (fderiv ℝ (g k) x) x := fun k =>
      ((hg_cd1 k).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
    have hgrad_d : HasFDerivAt gradSq
        (∑ k : Fin n, (2 * g k x) • fderiv ℝ (g k) x) x := by
      refine HasFDerivAt.fun_sum fun k _ => ?_
      have hsq : (fun z => (g k z) ^ 2) = fun z => g k z * g k z := funext fun z => sq (g k z)
      rw [hsq]
      convert (hg_d k).mul (hg_d k) using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hWi_d : ∀ i : Fin n, fderiv ℝ (W i) x (e i) =
        g i x * (gradSq x * g i x) +
        ψ x * ((∑ k : Fin n, 2 * g k x * H i k x) * g i x + gradSq x * H i i x) := by
      intro i
      have hprod1 := hgrad_d.mul (hg_d i)
      have hprod2 := hψ_d.mul hprod1
      have hW_eq : W i = ψ * (gradSq * g i) := rfl
      rw [hW_eq, hprod2.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, smul_eq_mul]
      change ψ x * (gradSq x * H i i x + g i x * ∑ k : Fin n, 2 * g k x * H i k x) +
        gradSq x * g i x * g i x = _
      ring
    simp_rw [hWi_d, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, g i x * (gradSq x * g i x)) = (gradSq x) ^ 2 := by
      have : ∀ i : Fin n, g i x * (gradSq x * g i x) = (g i x) ^ 2 * gradSq x := fun _ => by ring
      simp_rw [this, ← Finset.sum_mul]; dsimp [gradSq]; ring
    have h2 : (∑ i : Fin n, ψ x * ((∑ k : Fin n, 2 * g k x * H i k x) * g i x + gradSq x * H i i x)) =
        ψ x * (gradSq x * lap x + 2 * quadForm x) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hq : (∑ i : Fin n, (∑ k : Fin n, 2 * g k x * H i k x) * g i x) = 2 * quadForm x := by
        dsimp [quadForm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hq]; dsimp [lap]; ring
    rw [h1, h2]
  dsimp only [e] at hptW
  simp_rw [hptW] at hdivW
  -- Pointwise Cauchy–Schwarz `|quadForm x| ≤ gradSq x * √(hsSq x)`
  have hquad_bd : ∀ x, |quadForm x| ≤ gradSq x * Real.sqrt (hsSq x) := by
    intro x
    have hsq_le : (quadForm x) ^ 2 ≤ (gradSq x) ^ 2 * hsSq x := by
      -- Flatten `Fin n × Fin n` via iterated `Finset.sum_mul_sq_le_sq_mul_sq`
      have hinner : ∀ i : Fin n,
          (∑ k : Fin n, H i k x * g k x) ^ 2 ≤
            (∑ k : Fin n, (H i k x) ^ 2) * gradSq x := by
        intro i
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => H i k x) (fun k => g k x)
      have hrew : quadForm x = ∑ i : Fin n, g i x * (∑ k : Fin n, H i k x * g k x) := by
        dsimp [quadForm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      calc (∑ i : Fin n, g i x * (∑ k : Fin n, H i k x * g k x)) ^ 2
          ≤ (∑ i : Fin n, (g i x) ^ 2) * (∑ i : Fin n, (∑ k : Fin n, H i k x * g k x) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => g i x) _
        _ ≤ gradSq x * (∑ i : Fin n, (∑ k : Fin n, (H i k x) ^ 2) * gradSq x) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hinner i)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (gradSq x) ^ 2 * hsSq x := by
            rw [← Finset.sum_mul]; dsimp [hsSq]; ring
    have hgrad_nn : 0 ≤ gradSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hhs_nn : 0 ≤ hsSq x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_nn : 0 ≤ gradSq x * Real.sqrt (hsSq x) :=
      mul_nonneg hgrad_nn (Real.sqrt_nonneg _)
    rw [← sq_abs] at hsq_le
    refine le_of_pow_le_pow_left₀ two_ne_zero hrhs_nn ?_
    calc |quadForm x| ^ 2 ≤ (gradSq x) ^ 2 * hsSq x := hsq_le
      _ = (gradSq x * Real.sqrt (hsSq x)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hhs_nn]
  -- Check integrability of all terms in `miranda_nirenberg_abstract_ibp`
  have hint_g4 : Integrable (fun x => (gradSq x) ^ 2) :=
    hint_of_cont _ (hgrad_cont.pow 2) fun x hx => by
      dsimp [gradSq]; simp [hg_zero_out x hx]
  have hint_glap : Integrable (fun x => gradSq x * |lap x|) :=
    hint_of_cont _ (hgrad_cont.mul hlap_cont.abs) fun x hx => by
      dsimp [gradSq]; simp [hg_zero_out x hx]
  have hint_ghs : Integrable (fun x => gradSq x * Real.sqrt (hsSq x)) :=
    hint_of_cont _ (hgrad_cont.mul (Real.continuous_sqrt.comp hhs_cont)) fun x hx => by
      dsimp [gradSq]; simp [hg_zero_out x hx]
  have hquad_cont : Continuous quadForm := by dsimp [quadForm]; fun_prop
  have hint_rhs : Integrable (fun x => ψ x * (gradSq x * lap x + 2 * quadForm x)) :=
    hint_of_cont _ (hψ_cd.continuous.mul ((hgrad_cont.mul hlap_cont).add
      (continuous_const.mul hquad_cont))) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have h_ibp : ∫ x, (gradSq x) ^ 2 = - ∫ x, ψ x * (gradSq x * lap x + 2 * quadForm x) := by
    rw [integral_add hint_g4 hint_rhs, add_eq_zero_iff_eq_neg] at hdivW
    exact hdivW
  refine ⟨h_isom, miranda_nirenberg_abstract_ibp volume ψ gradSq lap hsSq quadForm hB hψ_bd
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hquad_bd hint_g4 hint_lap2 hint_hs hint_glap hint_ghs hint_rhs h_isom h_ibp⟩

/-! ## 4. Exact 1D Sharp Sz.-Nagy Constant `9 / π²` (`Decimal Bounds, Lobe Bound, & Soliton`) -/

/-- **Decimal Sandwich & Sub-Unity Bound for the Sharp 1D Sz.-Nagy Constant `9 / π²`:**
`0.91189 < 9 / π² < 0.91190 < 1`. -/
theorem sz_nagy_sharp_1d_constant_bounds :
    (0.91189 : ℝ) < 9 / Real.pi ^ 2 ∧
    9 / Real.pi ^ 2 < (0.91190 : ℝ) ∧
    9 / Real.pi ^ 2 < 1 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  have hsq_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hsq_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi hpi_pos.le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hsq_pos]
    nlinarith
  · rw [div_lt_iff₀ hsq_pos]
    nlinarith
  · rw [div_lt_one hsq_pos]
    nlinarith

/-- Exact Beta/arcsin integral identity on `[0, M]` (`M > 0`):
`∫ s in 0..M, √(max 0 (s - s⁴ / M³)) = (π / 6) * M ^ (3 / 2)`. -/
theorem sz_nagy_beta_integral_eval {M : ℝ} (hM : 0 < M) :
    ∫ s in (0 : ℝ)..M, Real.sqrt (max 0 (s - s ^ 4 / M ^ 3)) =
      (Real.pi / 6) * M ^ (3 / 2 : ℝ) := by
  let G_unit : ℝ → ℝ := fun r => r * Real.sqrt (1 - r ^ 2) + Real.arcsin r
  let F_M : ℝ → ℝ := fun s => (M ^ (3 / 2 : ℝ) / 3) * G_unit ((max 0 (s / M)) ^ (3 / 2 : ℝ))
  have hG_cont : Continuous G_unit := by
    dsimp [G_unit]
    fun_prop
  have hF_cont : ContinuousOn F_M (Set.Icc 0 M) := by
    refine Continuous.continuousOn ?_
    dsimp [F_M]
    refine continuous_const.mul (hG_cont.comp ?_)
    exact (continuous_const.max (continuous_id.div_const M)).rpow_const fun _ => Or.inr (by norm_num)
  -- Derivative of `F_M` on the open interval `Ioo 0 M`
  have hF_deriv : ∀ s ∈ Set.Ioo 0 M \ (∅ : Set ℝ),
      HasDerivAt F_M (Real.sqrt (max 0 (s - s ^ 4 / M ^ 3))) s := by
    rintro s ⟨⟨hs0, hsM⟩, _⟩
    set t : ℝ := s / M
    have ht0 : 0 < t := div_pos hs0 hM
    have ht1 : t < 1 := (div_lt_one hM).2 hsM
    set r : ℝ := t ^ (3 / 2 : ℝ)
    have hr0 : 0 < r := Real.rpow_pos_of_pos ht0 _
    have hr1 : r < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
    have hr_sq : r ^ 2 = t ^ 3 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast t 3]
      dsimp [r]
      rw [← Real.rpow_mul ht0.le]
      congr 1; norm_num
    have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith [pow_lt_one₀ hr0.le hr1 (by norm_num : 2 ≠ 0)]
    -- Derivative of `G_unit` at `r ∈ (0, 1)` is `2 * √(1 - r²)`
    have hG_d : HasDerivAt G_unit (2 * Real.sqrt (1 - r ^ 2)) r := by
      have hd_sq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub 1
      have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) r := hd_sq.sqrt h1mr2_pos.ne'
      have hd_prod : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - x ^ 2))
          (1 * Real.sqrt (1 - r ^ 2) + r * ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2)))) r :=
        (hasDerivAt_id r).mul hd_sqrt
      have hd_arc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - r ^ 2)) r :=
        Real.hasDerivAt_arcsin (by linarith) (by linarith)
      refine (hd_prod.add hd_arc).congr_deriv ?_
      have hsq_r : Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) = 1 - r ^ 2 :=
        Real.mul_self_sqrt h1mr2_pos.le
      have hne_sq : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1mr2_pos).ne'
      field_simp [hne_sq]
      nlinarith [Real.sq_sqrt h1mr2_pos.le]
    -- Derivative of `s ↦ (s / M) ^ (3 / 2)` on `Ioo 0 M` (agrees locally with `(max 0 (s / M))^(3/2)`)
    have hd_div : HasDerivAt (fun x : ℝ => x / M) (1 / M) s := by
      simpa [one_div] using (hasDerivAt_id s).div_const M
    have hd_rpow : HasDerivAt (fun x : ℝ => (x / M) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (1 / M)) s := by
      have hp := (Real.hasDerivAt_rpow_const (p := 3 / 2) (x := t) (Or.inl ht0.ne')).comp s hd_div
      exact hp.congr_deriv (by norm_num)
    have hd_clean : HasDerivAt (fun x : ℝ => (M ^ (3 / 2 : ℝ) / 3) * G_unit ((x / M) ^ (3 / 2 : ℝ)))
        ((M ^ (3 / 2 : ℝ) / 3) * (2 * Real.sqrt (1 - r ^ 2) *
          ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (1 / M)))) s :=
      (hG_d.comp s hd_rpow).const_mul (M ^ (3 / 2 : ℝ) / 3)
    -- Match `F_M` on the open neighborhood `Ioi 0` of `s`
    have hev : F_M =ᶠ[𝓝 s] (fun x : ℝ => (M ^ (3 / 2 : ℝ) / 3) * G_unit ((x / M) ^ (3 / 2 : ℝ))) := by
      filter_upwards [Ioi_mem_nhds hs0] with x hx
      dsimp [F_M]
      rw [max_eq_right (div_pos hx hM).le]
    refine (hd_clean.congr_of_eventuallyEq hev).congr_deriv ?_
    -- Simplify derivative value to `√(max 0 (s - s⁴ / M³))`
    have hs_pos_term : 0 < s - s ^ 4 / M ^ 3 := by
      have : s - s ^ 4 / M ^ 3 = s * (1 - t ^ 3) := by dsimp [t]; field_simp [hM.ne']
      rw [this, ← hr_sq]; positivity
    rw [max_eq_right hs_pos_term.le, hr_sq]
    have hM_half : M ^ (3 / 2 : ℝ) * (1 / M) = Real.sqrt M := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hM]
      congr 1; norm_num
    have ht_half : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
    calc (M ^ (3 / 2 : ℝ) / 3) * (2 * Real.sqrt (1 - t ^ 3) * ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (1 / M)))
        = (M ^ (3 / 2 : ℝ) * (1 / M)) * t ^ (1 / 2 : ℝ) * Real.sqrt (1 - t ^ 3) := by ring
      _ = Real.sqrt M * Real.sqrt t * Real.sqrt (1 - t ^ 3) := by rw [hM_half, ht_half]
      _ = Real.sqrt (M * t * (1 - t ^ 3)) := by
          rw [← Real.sqrt_mul hM.le, ← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (s - s ^ 4 / M ^ 3) := by
          congr 1; dsimp [t]; field_simp [hM.ne']
  have hint_φ : IntervalIntegrable (fun s => Real.sqrt (max 0 (s - s ^ 4 / M ^ 3))) volume 0 M := by
    refine Continuous.intervalIntegrable ?_ 0 M
    fun_prop
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le F_M _ hM.le
    Set.countable_empty hF_cont hF_deriv hint_φ]
  have hF0 : F_M 0 = 0 := by
    dsimp [F_M, G_unit]
    rw [zero_div, max_self, Real.zero_rpow (by norm_num)]
    simp
  have hFM : F_M M = (Real.pi / 6) * M ^ (3 / 2 : ℝ) := by
    dsimp [F_M, G_unit]
    rw [div_self hM.ne', max_eq_right zero_le_one, Real.one_rpow]
    simp [Real.arcsin_one]
    ring
  rw [hFM, hF0, sub_zero]

/-- **Exact 1D Single-Lobe Sz.-Nagy Inequality with Sharp Constant `9 / π²`:**
For any `f: ℝ → ℝ` with `ContDiff ℝ 2 f`, `a ≤ b`, `B ≥ 0` (`∀ x ∈ Icc a b, |f x| ≤ B`),
`deriv f a = 0`, `deriv f b = 0`, and sign-definite derivative on `[a, b]`
(`(∀ x ∈ Icc a b, 0 ≤ deriv f x) ∨ (∀ x ∈ Icc a b, deriv f x ≤ 0)`),
`∫ x in a..b, (deriv f x) ^ 4 ≤ (9 / π ^ 2) * B ^ 2 * ∫ x in a..b, (deriv (deriv f) x) ^ 2`. -/
theorem sz_nagy_1d_single_lobe_sharp_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hf_bd : ∀ x ∈ Set.Icc a b, |f x| ≤ B)
    (hfa : deriv f a = 0) (hfb : deriv f b = 0)
    (hsign : (∀ x ∈ Set.Icc a b, 0 ≤ deriv f x) ∨ (∀ x ∈ Set.Icc a b, deriv f x ≤ 0)) :
    ∫ x in a..b, (deriv f x) ^ 4 ≤
      (9 / Real.pi ^ 2) * B ^ 2 * ∫ x in a..b, (deriv (deriv f) x) ^ 2 := by
  -- Reduce to `0 ≤ deriv f` on `Icc a b` by replacing `f` with `-f` if necessary
  suffices hpos_case : ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g →
      (∀ x ∈ Set.Icc a b, |g x| ≤ B) → deriv g a = 0 → deriv g b = 0 →
      (∀ x ∈ Set.Icc a b, 0 ≤ deriv g x) →
      ∫ x in a..b, (deriv g x) ^ 4 ≤
        (9 / Real.pi ^ 2) * B ^ 2 * ∫ x in a..b, (deriv (deriv g) x) ^ 2 by
    rcases hsign with hp | hn
    · exact hpos_case f hf hf_bd hfa hfb hp
    · have h_neg := hpos_case (-f) hf.neg (fun x hx => by simpa using hf_bd x hx)
        (by simp [deriv.neg, hfa]) (by simp [deriv.neg, hfb])
        (fun x hx => by simp [deriv.neg]; exact hn x hx)
      have h1 : ∀ x : ℝ, (deriv (-f) x) ^ 4 = (deriv f x) ^ 4 := by
        intro x; rw [deriv.neg]; ring
      have h2 : ∀ x : ℝ, (deriv (deriv (-f)) x) ^ 2 = (deriv (deriv f) x) ^ 2 := by
        intro x
        have hd1 : deriv (-f) = -deriv f := funext fun y => deriv.neg
        rw [hd1, deriv.neg]
        ring
      simp_rw [h1, h2] at h_neg
      exact h_neg
  intro g hg hg_bd hga hgb hg_nn
  let u := deriv g
  let u' := deriv u
  have hu_cd1 : ContDiff ℝ 1 u := hg.iterate_deriv' 1 1
  have hu_cont : Continuous u := hu_cd1.continuous
  have hu'_cont : Continuous u' := (hg.iterate_deriv' 0 2).continuous
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  -- Attain maximum `M = u x₀` on compact `Icc a b`
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab) hu_cont.continuousOn
  set M : ℝ := u x₀
  have hM_nn : 0 ≤ M := hg_nn x₀ hx₀_mem
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · -- `M = 0` forces `u ≡ 0` on `Icc a b`
    have hu0 : ∀ x ∈ Set.Icc a b, (u x) ^ 4 = 0 := by
      intro x hx
      have hle : u x ≤ 0 := hM0 ▸ isMaxOn_iff.1 hx₀_max x hx
      have heq0 : u x = 0 := le_antisymm hle (hg_nn x hx)
      simp [heq0]
    rw [intervalIntegral.integral_of_le hab,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => hu0 x (Set.Ioc_subset_Icc_self hx)]
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg fun _ => sq_nonneg _
  · -- `M > 0`: define continuous integrand `φ s = √(max 0 (s - s⁴ / M³))` and `G v = ∫_0^v φ`
    let φ : ℝ → ℝ := fun s => Real.sqrt (max 0 (s - s ^ 4 / M ^ 3))
    have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
    let G : ℝ → ℝ := fun v => ∫ s in (0 : ℝ)..v, φ s
    have hG_deriv : ∀ v : ℝ, HasDerivAt G (φ v) v := fun v =>
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 v)
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 v)) hφ_cont.continuousAt
    have hGu_deriv : ∀ x : ℝ, HasDerivAt (fun y => G (u y)) (φ (u x) * u' x) x := fun x =>
      (hG_deriv (u x)).comp x ((hu_cd1.contDiffAt.differentiableAt one_ne_zero).hasDerivAt)
    have hGu_cont : Continuous (fun x => φ (u x) * u' x) := (hφ_cont.comp hu_cont).mul hu'_cont
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    have hGM : G M = (Real.pi / 6) * M ^ (3 / 2 : ℝ) := sz_nagy_beta_integral_eval hM_pos
    -- FTC on `[a, x₀]` and `[x₀, b]`
    have hftc_left : G M = ∫ x in a..x₀, φ (u x) * u' x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hGu_deriv x) (hGu_cont.intervalIntegrable a x₀)
      have hua : G (u a) = 0 := by dsimp [u]; rw [hga, hG0]
      linarith
    have hftc_right : G M = ∫ x in x₀..b, -(φ (u x) * u' x) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hGu_deriv x).neg) (hGu_cont.neg.intervalIntegrable x₀ b)
      simp only [Pi.neg_apply] at h
      have hub : G (u b) = 0 := by dsimp [u]; rw [hgb, hG0]
      dsimp [M]
      linarith
    have hφ_nn : ∀ v, 0 ≤ φ v := fun _ => Real.sqrt_nonneg _
    have h2GM_le : 2 * G M ≤ ∫ x in a..b, φ (u x) * |u' x| := by
      have hl : G M ≤ ∫ x in a..x₀, φ (u x) * |u' x| := by
        rw [hftc_left]
        refine intervalIntegral.integral_mono_on hx₀_mem.1 (hGu_cont.intervalIntegrable a x₀)
          (((hφ_cont.comp hu_cont).mul hu'_cont.abs).intervalIntegrable a x₀) fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (hφ_nn _)
      have hr : G M ≤ ∫ x in x₀..b, φ (u x) * |u' x| := by
        rw [hftc_right]
        refine intervalIntegral.integral_mono_on hx₀_mem.2 (hGu_cont.neg.intervalIntegrable x₀ b)
          (((hφ_cont.comp hu_cont).mul hu'_cont.abs).intervalIntegrable x₀ b) fun x _ => ?_
        calc -(φ (u x) * u' x) = φ (u x) * (-u' x) := by ring
          _ ≤ φ (u x) * |u' x| := mul_le_mul_of_nonneg_left (neg_le_abs _) (hφ_nn _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (((hφ_cont.comp hu_cont).mul hu'_cont.abs).intervalIntegrable (μ := volume) a x₀)
        (((hφ_cont.comp hu_cont).mul hu'_cont.abs).intervalIntegrable (μ := volume) x₀ b)
      dsimp only [Pi.mul_apply, Function.comp_apply] at hadd
      linarith
    -- On `Icc a b`, `0 ≤ u x ≤ M`, so `(φ (u x))² = u x - (u x)⁴ / M³`!
    have hφ_sq_on : ∀ x ∈ Set.Icc a b, (φ (u x)) ^ 2 = u x - (u x) ^ 4 / M ^ 3 := by
      intro x hx
      have hux0 : 0 ≤ u x := hg_nn x hx
      have huxM : u x ≤ M := isMaxOn_iff.1 hx₀_max x hx
      have hdiff_nn : 0 ≤ u x - (u x) ^ 4 / M ^ 3 := by
        have hpow : (u x) ^ 4 ≤ u x * M ^ 3 := by
          calc (u x) ^ 4 = u x * (u x) ^ 3 := by ring
            _ ≤ u x * M ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hux0 huxM 3) hux0
        have := (div_le_iff₀ (pow_pos hM_pos 3)).2 hpow
        linarith
      dsimp [φ]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right hdiff_nn]
    -- Apply `integral_mul_sq_le` on `volume.restrict (Ioc a b)`!
    let μ_ab := volume.restrict (Set.Ioc a b)
    have hcs := integral_mul_sq_le μ_ab
      (f := fun x => φ (u x)) (g := fun x => |u' x|)
      (((hφ_cont.comp hu_cont).pow 2).integrableOn_Ioc)
      ((hu'_cont.abs.pow 2).integrableOn_Ioc)
      (((hφ_cont.comp hu_cont).mul hu'_cont.abs).integrableOn_Ioc)
    simp only [sq_abs] at hcs
    have h_lhs_pos : 0 ≤ 2 * G M := by rw [hGM]; positivity
    have hsq_2GM : (2 * G M) ^ 2 = (Real.pi ^ 2 / 9) * M ^ 3 := by
      rw [hGM]
      have hM3 : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast]
        congr 1; norm_num
      calc (2 * (Real.pi / 6 * M ^ (3 / 2 : ℝ))) ^ 2
          = (Real.pi ^ 2 / 9) * (M ^ (3 / 2 : ℝ)) ^ 2 := by ring
        _ = (Real.pi ^ 2 / 9) * M ^ 3 := by rw [hM3]
    have hφ2_eval : (∫ x, (φ (u x)) ^ 2 ∂μ_ab) =
        (∫ x in a..b, u x) - (∫ x in a..b, (u x) ^ 4) / M ^ 3 := by
      have hcongr : ∫ x in Set.Ioc a b, (φ (u x)) ^ 2 =
          ∫ x in Set.Ioc a b, (u x - (u x) ^ 4 / M ^ 3) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx => hφ_sq_on x (Set.Ioc_subset_Icc_self hx)
      dsimp [μ_ab]
      have hint_u4 : IntervalIntegrable (fun x => (u x) ^ 4 / M ^ 3) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) a b
      rw [hcongr, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_sub (hu_cont.intervalIntegrable a b) hint_u4,
        intervalIntegral.integral_div]
    -- Also `∫_a^b u = g b - g a ≤ 2 B`!
    set I₁ := ∫ x in a..b, u x
    set I₄ := ∫ x in a..b, (u x) ^ 4
    set I₂ := ∫ x in a..b, (u' x) ^ 2
    have hI₁_eq : I₁ = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hg.contDiffAt.differentiableAt (by norm_num)).hasDerivAt)
        (hu_cont.intervalIntegrable a b)
    have hI₁_le_2B : I₁ ≤ 2 * B := by
      have ha_bd := abs_le.1 (hg_bd a ⟨le_rfl, hab⟩)
      have hb_bd := abs_le.1 (hg_bd b ⟨hab, le_rfl⟩)
      linarith
    have hI₁_nn : 0 ≤ I₁ := by
      dsimp [I₁]; rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx => hg_nn x (Set.Ioc_subset_Icc_self hx))
    have hI₄_nn : 0 ≤ I₄ := by
      dsimp [I₄]; rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg fun _ => by positivity
    have hI₂_nn : 0 ≤ I₂ := by
      dsimp [I₂]; rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg fun _ => sq_nonneg _
    have hkey : (Real.pi ^ 2 / 9) * M ^ 3 ≤ (I₁ - I₄ / M ^ 3) * I₂ := by
      have h1 : (2 * G M) ^ 2 ≤ (∫ x in a..b, φ (u x) * |u' x|) ^ 2 :=
        pow_le_pow_left₀ h_lhs_pos h2GM_le 2
      rw [hsq_2GM, intervalIntegral.integral_of_le hab] at h1
      rw [hφ2_eval] at hcs
      dsimp [μ_ab] at hcs
      have hI₂_eq : ∫ y in Set.Ioc a b, (u' y) ^ 2 = I₂ :=
        (intervalIntegral.integral_of_le hab).symm
      rw [hI₂_eq] at hcs
      exact h1.trans hcs
    -- Note `I₁ - I₄ / M³ ≥ 0` because `(π² / 9) M³ > 0` forces `I₁ - I₄ / M³ > 0`!
    have hdiff_pos : 0 < I₁ - I₄ / M ^ 3 := by
      by_contra hnp
      push_neg at hnp
      have hnonpos : (I₁ - I₄ / M ^ 3) * I₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp hI₂_nn
      have hstrict : 0 < (Real.pi ^ 2 / 9) * M ^ 3 := by
        have := Real.pi_pos; positivity
      linarith
    -- Complete the square via AM-GM: `I₄ = (I₄ / M³) * M³ ≤ (9 / π²) * (I₄ / M³) * (I₁ - I₄ / M³) * I₂`
    -- and `X * (I₁ - X) ≤ I₁² / 4 ≤ (2 B)² / 4 = B²`!
    set X := I₄ / M ^ 3
    have hX_nn : 0 ≤ X := div_nonneg hI₄_nn (pow_pos hM_pos 3).le
    have hM3_le : M ^ 3 ≤ (9 / Real.pi ^ 2) * (I₁ - X) * I₂ := by
      have hpi_sq : 0 < Real.pi ^ 2 / 9 := by have := Real.pi_pos; positivity
      rw [← le_div_iff₀' hpi_sq] at hkey
      refine hkey.trans_eq ?_
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi0]
    have hamgm : X * (I₁ - X) ≤ B ^ 2 := by
      have h1 : X * (I₁ - X) ≤ I₁ ^ 2 / 4 := by nlinarith [sq_nonneg (2 * X - I₁)]
      have h2 : I₁ ^ 2 / 4 ≤ (2 * B) ^ 2 / 4 := by
        gcongr
      linarith
    calc I₄ = X * M ^ 3 := by dsimp [X]; field_simp [(pow_pos hM_pos 3).ne']
      _ ≤ X * ((9 / Real.pi ^ 2) * (I₁ - X) * I₂) := mul_le_mul_of_nonneg_left hM3_le hX_nn
      _ = (9 / Real.pi ^ 2) * (X * (I₁ - X)) * I₂ := by ring
      _ ≤ (9 / Real.pi ^ 2) * B ^ 2 * I₂ := by
          have hp9 : 0 ≤ 9 / Real.pi ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm hp9) hI₂_nn

/-- **Exact Algebraic Saturation on the Sz.-Nagy Soliton `(u_*')² = u_* - u_*⁴`:**
With `I₁ = 2 π / 3`, `I₄ = π / 3`, `I₂ = π / 3`, and `B_sol = I₁ / 2 = π / 3`, the ratio
`I₄ / (B_sol² * I₂)` equals `9 / π²` identically. -/
theorem sz_nagy_soliton_algebraic_saturation :
    let I₁ := 2 * Real.pi / 3
    let I₄ := Real.pi / 3
    let I₂ := Real.pi / 3
    let B_sol := I₁ / 2
    I₄ = (9 / Real.pi ^ 2) * B_sol ^ 2 * I₂ := by
  intro I₁ I₄ I₂ B_sol
  dsimp [I₁, I₄, I₂, B_sol]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  norm_num

/-! ## 5. Sub-`Λ` Vertical Spatial Square Function Bound (`≤ Λ m` and `≤ (1/2) κ m` Trace) -/

/-- `C^{1,1}` Stampacchia truncation primitive `Θ_Λ(s) = ∫_0^s min (max r 0) Λ dr`:
`0` for `s ≤ 0`, `s² / 2` on `[0, Λ]`, and `Λ s - Λ² / 2` for `s ≥ Λ`. -/
noncomputable def stampacchiaPrimitive (Λ s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ Λ then s ^ 2 / 2 else Λ * s - Λ ^ 2 / 2

/-- **Pointwise Envelope & Everywhere `C¹` Derivative of `stampacchiaPrimitive Λ` (`Λ > 0`):**
1. For all `s ≥ 0`, `0 ≤ stampacchiaPrimitive Λ s ≤ Λ * s`, and `stampacchiaPrimitive Λ s ≤ (1/2) * s²`;
2. For EVERY `s: ℝ` (`including the corners s = 0 and s = Λ`!),
   `HasDerivAt (stampacchiaPrimitive Λ) (min (max s 0) Λ) s`. -/
theorem stampacchia_primitive_properties {Λ : ℝ} (hΛ : 0 < Λ) :
    (∀ s : ℝ, 0 ≤ s →
      0 ≤ stampacchiaPrimitive Λ s ∧
      stampacchiaPrimitive Λ s ≤ Λ * s ∧
      stampacchiaPrimitive Λ s ≤ s ^ 2 / 2) ∧
    (∀ s : ℝ, HasDerivAt (stampacchiaPrimitive Λ) (min (max s 0) Λ) s) := by
  refine ⟨fun s hs => ?_, fun s => ?_⟩
  · unfold stampacchiaPrimitive
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · rw [if_neg (not_le.2 hs_pos)]
      split_ifs with hsΛ
      · refine ⟨by positivity, ?_, le_rfl⟩
        nlinarith
      · push_neg at hsΛ
        refine ⟨by nlinarith, by nlinarith, by nlinarith [sq_nonneg (s - Λ)]⟩
  · -- Prove `stampacchiaPrimitive Λ s = ∫ r in 0..s, min (max r 0) Λ` and apply FTC-1!
    let g_trunc : ℝ → ℝ := fun r => min (max r 0) Λ
    have hg_cont : Continuous g_trunc := (continuous_id.max continuous_const).min continuous_const
    have hftc : HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, g_trunc r) (g_trunc s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
    suffices heq : stampacchiaPrimitive Λ = fun x => ∫ r in (0 : ℝ)..x, g_trunc r by
      rwa [heq]
    ext x
    unfold stampacchiaPrimitive
    split_ifs with hx0 hxΛ
    · -- `x ≤ 0`: on `Icc x 0`, `g_trunc r = 0`
      symm
      rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hx0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      dsimp [g_trunc]
      rw [max_eq_right hr.2, min_eq_left hΛ.le]
    · -- `0 < x ≤ Λ`: on `[0, x]`, `g_trunc r = r`
      push_neg at hx0
      have hcongr : ∫ r in (0 : ℝ)..x, g_trunc r = ∫ r in (0 : ℝ)..x, r := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hx0.le] at hr
        dsimp [g_trunc]
        rw [max_eq_left hr.1, min_eq_left (hr.2.trans hxΛ)]
      rw [hcongr]
      have hd : ∀ r ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := fun r _ => by
        simpa using (hasDerivAt_pow 2 r).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 x)]
      ring
    · -- `Λ < x`: split `[0, x]` at `Λ` into `[0, Λ]` (`g_trunc r = r`) and `[Λ, x]` (`g_trunc r = Λ`)
      push_neg at hx0 hxΛ
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 Λ) (hg_cont.intervalIntegrable Λ x)]
      have h1 : ∫ r in (0 : ℝ)..Λ, g_trunc r = Λ ^ 2 / 2 := by
        have hc : ∫ r in (0 : ℝ)..Λ, g_trunc r = ∫ r in (0 : ℝ)..Λ, r := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le hΛ.le] at hr
          dsimp [g_trunc]; rw [max_eq_left hr.1, min_eq_left hr.2]
        rw [hc]
        have hd : ∀ r ∈ Set.uIcc 0 Λ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r := fun r _ => by
          simpa using (hasDerivAt_pow 2 r).div_const 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 Λ)]
        ring
      have h2 : ∫ r in Λ..x, g_trunc r = Λ * (x - Λ) := by
        have hc : ∫ r in Λ..x, g_trunc r = ∫ _r in Λ..x, Λ := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [Set.uIcc_of_le hxΛ.le] at hr
          dsimp [g_trunc]; rw [max_eq_left (hΛ.le.trans hr.1), min_eq_right hr.1]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [h1, h2]
      ring

/-- **Sub-`Λ` Spatial Square Function & Obstacle-Density `t = 0` Trace Bounds (`≤ Λ m`, `≤ (1/2) κ m`):**
On any measure space `(Y, m_Y)`:
1. (*Obstacle `t = 0` trace bound `≤ (1/2) κ m`:*) For any integrable `μ_obs: Y → ℝ` with
   `0 ≤ μ_obs y ≤ κ` (`κ ≥ 0`) and `∫ μ_obs ≤ m`, `(1/2) * ∫ (μ_obs y)² ≤ (1/2) * κ * m`;
2. (*Sub-`Λ` vertical spatial square function bound `≤ Λ m`:*) For `Λ > 0`, any integrable
   initial profile `u₀: Y → ℝ` (`0 ≤ u₀ y`, `∫ u₀ ≤ m`, with integrable `Θ_Λ ∘ u₀`), and any
   spatial square-function energy `G_spat_sub_Λ` satisfying the parabolic Stampacchia dissipation
   bound `G_spat_sub_Λ ≤ ∫ y, stampacchiaPrimitive Λ (u₀ y) ∂m_Y`, we have `G_spat_sub_Λ ≤ Λ * m`
   (and at `Λ = 2 * κ` for `κ > 0`, `G_spat_sub_Λ ≤ 2 * κ * m`). -/
theorem sub_lambda_spatial_square_function_and_trace_bounds
    {Y : Type*} [MeasurableSpace Y] (m_Y : Measure Y)
    {κ Λ m G_spat_sub_Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 < Λ)
    (μ_obs u₀ : Y → ℝ)
    (hμ_nn : ∀ y, 0 ≤ μ_obs y) (hμ_hi : ∀ y, μ_obs y ≤ κ)
    (hμ_int : Integrable μ_obs m_Y) (hμ_sq_int : Integrable (fun y => (μ_obs y) ^ 2) m_Y)
    (hμ_mass : ∫ y, μ_obs y ∂m_Y ≤ m)
    (hu₀_nn : ∀ y, 0 ≤ u₀ y) (hu₀_int : Integrable u₀ m_Y)
    (hΘ_int : Integrable (fun y => stampacchiaPrimitive Λ (u₀ y)) m_Y)
    (hu₀_mass : ∫ y, u₀ y ∂m_Y ≤ m)
    (hdissip : G_spat_sub_Λ ≤ ∫ y, stampacchiaPrimitive Λ (u₀ y) ∂m_Y) :
    ((1 / 2 : ℝ) * ∫ y, (μ_obs y) ^ 2 ∂m_Y ≤ (1 / 2 : ℝ) * κ * m) ∧
    (G_spat_sub_Λ ≤ Λ * m) := by
  constructor
  · have hpt : ∀ y, (μ_obs y) ^ 2 ≤ κ * μ_obs y := fun y => by
      calc (μ_obs y) ^ 2 = μ_obs y * μ_obs y := sq _
        _ ≤ κ * μ_obs y := mul_le_mul_of_nonneg_right (hμ_hi y) (hμ_nn y)
    have hint_le : ∫ y, (μ_obs y) ^ 2 ∂m_Y ≤ κ * m := by
      calc ∫ y, (μ_obs y) ^ 2 ∂m_Y
          ≤ ∫ y, κ * μ_obs y ∂m_Y := integral_mono hμ_sq_int (hμ_int.const_mul κ) hpt
        _ = κ * ∫ y, μ_obs y ∂m_Y := integral_const_mul κ _
        _ ≤ κ * m := mul_le_mul_of_nonneg_left hμ_mass hκ
    linarith
  · have hΘ_le : ∀ y, stampacchiaPrimitive Λ (u₀ y) ≤ Λ * u₀ y :=
      fun y => ((stampacchia_primitive_properties hΛ).1 (u₀ y) (hu₀_nn y)).2.1
    calc G_spat_sub_Λ
        ≤ ∫ y, stampacchiaPrimitive Λ (u₀ y) ∂m_Y := hdissip
      _ ≤ ∫ y, Λ * u₀ y ∂m_Y := integral_mono hΘ_int (hu₀_int.const_mul Λ) hΘ_le
      _ = Λ * ∫ y, u₀ y ∂m_Y := integral_const_mul Λ _
      _ ≤ Λ * m := mul_le_mul_of_nonneg_left hu₀_mass hΛ.le

end EuclideanMaximal
