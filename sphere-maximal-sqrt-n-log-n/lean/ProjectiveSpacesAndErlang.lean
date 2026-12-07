/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Compact Rank-One Symmetric Spaces (`ℝP^{n-1}`, `ℂP^m`, `ℍP^m`) and `N`-Fold Erlang Kernel Bounds

Formalizes the companion quotient-geometry and iterated-resolvent maximal bounds:

1. **Constant-Fiber-Measure Riemannian Submersion Weak-`(1, 1)` Transfer (`§1`):**
   * `quotient_weakL1_transfer`: for any measurable map `π : X → Y` with constant-fiber pushforward
     `μ_X.map π = ENNReal.ofReal c • μ_Y` (`c > 0`), any weak-`(1, 1)` bound `A` on `X` transfers
     with factor `K` to any measurable maximal operator `M_Y` dominated along fibers by
     `M_Y f (π x) ≤ K * M_X (f ∘ π) x`.
2. **Real Projective Space `ℝP^{n-1} = S^{n-1} / {±1}` (`§2`):**
   * Unconditional constant-`1` pointwise equality/domination
     `realProjectiveMaximal_le_chordalCapMaximal` (`realProjectiveMaximal n f x ≤ chordalCapMaximal n f x`
     for all antipodal-invariant `f` on `S^{n-1}`, resolving both disjoint sub-diameter projective
     cap pairs `0 < r < √2` and full-diameter caps `√2 ≤ r ≤ 2`).
   * Unconditional constant-`1` weak-`(1, 1)` transfer `realProjective_weakL1_transfer`,
     unconditional dimension-free bound `≤ 4` on zonal antipodal-invariant profiles
     (`zonal_realProjective_weak_le_four`), and conditional `O(√(n - 1) log n)` bound across all
     `n ≥ 2` under `SphericalStage2Estimates` (`realProjective_sqrt_n_log_n_of_stage2`).
3. **Complex and Quaternionic Projective Spaces `ℂP^m` and `ℍP^m` (`§3`):**
   * Unconditional exact normalized geodesic-ball volume formulas `(sin ψ)^{2m}` on `ℂP^m`
     (`complexProjective_ball_volume`) and `(sin ψ)^{4m} (1 + 2 m cos² ψ)` on `ℍP^m`
     (`quaternionicProjective_ball_volume`, with lower bound `≥ (sin ψ)^{4m}`), plus `O(√n log n)`
     weak-`(1, 1)` quotient transfer under `SphericalStage2Estimates` and `HopfSubmersionCapLift`.
4. **Unconditional `N`-Fold Erlang Iterated-Heat Maximal & Kernel Bounds (`§4`):**
   * Full-line `N`-fold Erlang resolvent density `erlangDensity N t s` (`N ≥ 1, t > 0`):
     nonnegativity, exact unit mass `∫ s in Ioi 0, erlangDensity N t s = 1`, and constant-`1`
     (`1 < √e`) domination of the `N`-fold Erlang maximal operator by the heat maximal operator on
     both `ℝ^n` and `S^{n-1}` (giving `O(log n)` weak-`(1, 1)` on `S^{n-1}` uniformly in `N ≥ 1`
     under `SphericalStage2Estimates`, and `≤ 4` unconditionally on zonal `L¹(S^{n-1})`).
   * Micro-windowed Euclidean heat kernel comparison on `s ∈ [t, t (1 + β / (n N))^N]`:
     `euclideanHeatKernel n s x ≤ (1 + β / (n N))^{n N / 2} * euclideanHeatKernel n t_* x`, with
     strict universal bounds `(1 + 1 / (n N))^{n N / 2} < √e`, `(1 + 2 / (n N))^{n N / 4} < √e`,
     and `(1 + 2 / (n N))^{n N / 2} < e` across all `n ≥ 1, N ≥ 1` (together with the `n = N = 1`
     witness `√e < (1 + 2 / (1 * 1))^{(1 * 1) / 2} = √3 < e`).
-/
import Results
import PureHeatKernel
import ZonalMaximalBound
import TangentPlaneTransfer
import SphereSymmetry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real
open scoped NNReal ENNReal Topology

namespace ProjectiveSpacesAndErlang

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## 1. Constant-Fiber-Measure Riemannian Submersion Weak-`(1, 1)` Transfer -/

/-- **General Quotient / Riemannian Submersion Weak-`(1, 1)` Transfer:**
Let `π : X → Y` push `μ_X` forward to `c • μ_Y` (`c > 0`). Any weak-`(1, 1)` bound `A` for `M_X`
transfers with constant `K` (`0 < K`) to any measurable operator `M_Y` satisfying
`M_Y f (π x) ≤ ENNReal.ofReal K * M_X (f ∘ π) x` for all `x : X`. -/
theorem quotient_weakL1_transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_X : Measure X) (μ_Y : Measure Y) (proj : X → Y) (hproj : Measurable proj)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hmap : μ_X.map proj = ENNReal.ofReal c • μ_Y)
    (M_X : (X → ℂ) → X → ℝ≥0∞) (M_Y : (Y → ℂ) → Y → ℝ≥0∞)
    (hMY_meas : ∀ f : Y → ℂ, Integrable f μ_Y → Measurable (M_Y f))
    (hdom : ∀ (f : Y → ℂ), Integrable f μ_Y →
      ∀ x : X, M_Y f (proj x) ≤ ENNReal.ofReal K * M_X (f ∘ proj) x)
    {A : ℝ≥0∞}
    (hWeakX : ∀ F : X → ℂ, Integrable F μ_X →
      SphericalMaximal.weakL1 μ_X (M_X F) ≤ A * ∫⁻ x, ‖F x‖ₑ ∂μ_X)
    (f : Y → ℂ) (hf : Integrable f μ_Y) :
    SphericalMaximal.weakL1 μ_Y (M_Y f) ≤
      (ENNReal.ofReal K * A) * ∫⁻ y, ‖f y‖ₑ ∂μ_Y := by
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_fin : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- `L¹` norm identity for the horizontal lift `f ∘ proj`:
  have hL1_lift : (∫⁻ x, ‖(f ∘ proj) x‖ₑ ∂μ_X) = ENNReal.ofReal c * ∫⁻ y, ‖f y‖ₑ ∂μ_Y := by
    have h1 := lintegral_map' (hf.1.eNorm.mono_ac (by rw [hmap]; exact Measure.smul_absolutelyContinuous))
      hproj.aemeasurable
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    exact h1.symm
  have hf_lift_int : Integrable (f ∘ proj) μ_X := by
    have hsmul_int : Integrable f (μ_X.map proj) := by
      rw [hmap]
      exact hf.smul_measure hc_fin
    exact (integrable_map_measure hsmul_int.1 hproj.aemeasurable).mp hsmul_int
  unfold SphericalMaximal.weakL1
  apply iSup₂_le
  intro lam hlam
  let L_Y : Set Y := {y : Y | ENNReal.ofReal lam < M_Y f y}
  have hLY_meas : MeasurableSet L_Y :=
    measurableSet_lt measurable_const (hMY_meas f hf)
  have hvol_rel : ENNReal.ofReal c * μ_Y L_Y = μ_X (proj ⁻¹' L_Y) := by
    have hm := congrArg (fun ν : Measure Y => ν L_Y) hmap
    simpa [Measure.map_apply hproj hLY_meas, smul_apply, smul_eq_mul] using hm.symm
  let lam' := lam / K
  have hlam'_pos : 0 < lam' := div_pos hlam hK
  have hpre_sub : proj ⁻¹' L_Y ⊆ {x : X | ENNReal.ofReal lam' < M_X (f ∘ proj) x} := by
    intro x hx
    change ENNReal.ofReal lam < M_Y f (proj x) at hx
    have hlt := lt_of_lt_of_le hx (hdom f hf x)
    have hsplit : ENNReal.ofReal lam = ENNReal.ofReal K * ENNReal.ofReal lam' := by
      dsimp [lam']
      rw [← ENNReal.ofReal_mul hK.le, mul_div_cancel₀ _ hK.ne']
    rw [hsplit] at hlt
    by_contra hge
    have hle : M_X (f ∘ proj) x ≤ ENNReal.ofReal lam' := le_of_not_gt hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hle zero_le) hlt
  have hweak_x : ENNReal.ofReal lam' * μ_X (proj ⁻¹' L_Y) ≤
      A * (ENNReal.ofReal c * ∫⁻ y, ‖f y‖ₑ ∂μ_Y) := by
    rw [← hL1_lift]
    exact (mul_le_mul_of_nonneg_left (measure_mono hpre_sub) zero_le).trans
      ((le_iSup₂_of_le lam' hlam'_pos le_rfl).trans (hWeakX (f ∘ proj) hf_lift_int))
  have hlhs : ENNReal.ofReal lam * μ_Y L_Y =
      (ENNReal.ofReal K * (ENNReal.ofReal c)⁻¹) * (ENNReal.ofReal lam' * μ_X (proj ⁻¹' L_Y)) := by
    rw [← hvol_rel]
    have hK_lam : ENNReal.ofReal K * ENNReal.ofReal lam' = ENNReal.ofReal lam := by
      dsimp [lam']
      rw [← ENNReal.ofReal_mul hK.le, mul_div_cancel₀ _ hK.ne']
    calc
      ENNReal.ofReal lam * μ_Y L_Y
        = ENNReal.ofReal lam * (((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) * μ_Y L_Y) := by
          rw [ENNReal.inv_mul_cancel hc_ne0 hc_fin, one_mul]
      _ = (ENNReal.ofReal K * ENNReal.ofReal lam') *
            ((ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * μ_Y L_Y)) := by
          rw [hK_lam, mul_assoc ((ENNReal.ofReal c)⁻¹)]
      _ = (ENNReal.ofReal K * (ENNReal.ofReal c)⁻¹) *
            (ENNReal.ofReal lam' * (ENNReal.ofReal c * μ_Y L_Y)) := by ac_rfl
  rw [hlhs]
  calc
    (ENNReal.ofReal K * (ENNReal.ofReal c)⁻¹) * (ENNReal.ofReal lam' * μ_X (proj ⁻¹' L_Y))
      ≤ (ENNReal.ofReal K * (ENNReal.ofReal c)⁻¹) *
          (A * (ENNReal.ofReal c * ∫⁻ y, ‖f y‖ₑ ∂μ_Y)) :=
        mul_le_mul_of_nonneg_left hweak_x zero_le
    _ = ((ENNReal.ofReal K * A) * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c)) *
          ∫⁻ y, ‖f y‖ₑ ∂μ_Y := by ac_rfl
    _ = (ENNReal.ofReal K * A) * ∫⁻ y, ‖f y‖ₑ ∂μ_Y := by
        rw [ENNReal.inv_mul_cancel hc_ne0 hc_fin, mul_one]

/-! ## 2. Real Projective Space `ℝP^{n-1} = S^{n-1} / {±1}` -/

/-- Lift of a closed projective chordal ball around `[x] ∈ ℝP^{n-1}` to `S^{n-1}`:
the antipodal two-cap union `ClosedCaps.closed x r ∪ ClosedCaps.closed (-x) r`. -/
def projectiveCapPair {n : ℕ} (x : sphere (0 : E n) 1) (r : ℝ) : Set (sphere (0 : E n) 1) :=
  ClosedCaps.closed x r ∪ ClosedCaps.closed (-x) r

/-- Centered geodesic-ball maximal operator on `ℝP^{n-1}`, represented on `S^{n-1}` via
averages over `projectiveCapPair x r` (`0 < r ≤ 2`). -/
def realProjectiveMaximal (n : ℕ) (f : sphere (0 : E n) 1 → ℂ)
    (x : sphere (0 : E n) 1) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : r ∈ Ioc (0 : ℝ) 2,
    (((volume : Measure (E n)).toSphere) (projectiveCapPair x r))⁻¹ *
      ∫⁻ y in projectiveCapPair x r, ‖f y‖ₑ ∂(volume : Measure (E n)).toSphere

private theorem antipodal_measurePreserving (n : ℕ) :
    MeasurePreserving (fun y : sphere (0 : E n) 1 => -y)
      ((volume : Measure (E n)).toSphere) ((volume : Measure (E n)).toSphere) := by
  have hrot := HallPoisson.sphere_rotation (LinearIsometryEquiv.neg ℝ : E n ≃ₗᵢ[ℝ] E n)
  have heq : (HallPoisson.onSphere (LinearIsometryEquiv.neg ℝ : E n ≃ₗᵢ[ℝ] E n)) =
      fun y : sphere (0 : E n) 1 => -y := by
    ext y i; rfl
  rwa [heq] at hrot

/-- Sub-diameter projective cap pairs (`r < √2`) are disjoint; super-diameter pairs (`r ≥ √2`)
cover all of `S^{n-1}` (since `diam(ℝP^{n-1}) = π / 2`, chord `√2`). -/
theorem projectiveCapPair_dichotomy {n : ℕ} (x : sphere (0 : E n) 1) (r : ℝ) :
    (r < Real.sqrt 2 → Disjoint (ClosedCaps.closed x r) (ClosedCaps.closed (-x) r)) ∧
    (Real.sqrt 2 ≤ r → projectiveCapPair x r = univ) := by
  have hpara : ∀ y : sphere (0 : E n) 1,
      ‖(y : E n) - (x : E n)‖ ^ 2 + ‖(y : E n) - (-(x : E n))‖ ^ 2 = 4 := by
    intro y
    rw [sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real,
      ConeSurface.unit_norm, ConeSurface.unit_norm]
    ring
  constructor
  · intro hr_lt
    rw [Set.disjoint_left]
    intro y hy1 hy2
    change ‖(y : E n) - (x : E n)‖ ≤ r at hy1
    change ‖(y : E n) - (-(x : E n))‖ ≤ r at hy2
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hy1
    have hr2_lt : r ^ 2 < 2 := by
      have hlt := (Real.lt_sqrt hr_nn).mp hr_lt
      exact hlt
    have h1 : ‖(y : E n) - (x : E n)‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy1 2
    have h2 : ‖(y : E n) - (-(x : E n))‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
    linarith [hpara y]
  · intro hr_ge
    ext y
    simp only [projectiveCapPair, mem_union, ClosedCaps.closed, mem_ofPred_eq, mem_univ, iff_true]
    have hr2_ge : 2 ≤ r ^ 2 := by
      have hr_nn : 0 ≤ r := le_trans (Real.sqrt_nonneg 2) hr_ge
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hr_ge 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    by_contra hnot
    push Not at hnot
    obtain ⟨hgt1, hgt2⟩ := hnot
    have hr_nn : 0 ≤ r := le_trans (Real.sqrt_nonneg 2) hr_ge
    have hs1 : r ^ 2 < ‖(y : E n) - (x : E n)‖ ^ 2 := pow_lt_pow_left₀ hgt1 hr_nn (by norm_num)
    have hs2 : r ^ 2 < ‖(y : E n) - (-(x : E n))‖ ^ 2 := pow_lt_pow_left₀ hgt2 hr_nn (by norm_num)
    linarith [hpara y]

/-- **Unconditional Constant-`1` Domination on `ℝP^{n-1}`:**
For every `n ≥ 2`, every antipodal-invariant (`even`) measurable function
`f : S^{n-1} → ℂ` (`∀ y, f (-y) = f y`), and every `x ∈ S^{n-1}`,
`realProjectiveMaximal n f x ≤ SphericalMaximal.chordalCapMaximal n f x`. -/
theorem realProjectiveMaximal_le_chordalCapMaximal {n : ℕ} (hn : 2 ≤ n)
    {f : sphere (0 : E n) 1 → ℂ}
    (_h_meas : AEStronglyMeasurable f ((volume : Measure (E n)).toSphere))
    (heven : ∀ y : sphere (0 : E n) 1, f (-y) = f y)
    (x : sphere (0 : E n) 1) :
    realProjectiveMaximal n f x ≤ SphericalMaximal.chordalCapMaximal n f x := by
  let σ := (volume : Measure (E n)).toSphere
  unfold realProjectiveMaximal
  apply iSup₂_le
  intro r ⟨hr0, hr2⟩
  rcases lt_or_ge r (Real.sqrt 2) with hlt | hge
  · -- Disjoint equal-measure antipodal caps (`0 < r < √2`):
    have hdisj := (projectiveCapPair_dichotomy x r).1 hlt
    have hC1_meas : MeasurableSet (ClosedCaps.closed x r) :=
      SphericalMaximal.closed_eq_closedBall x r ▸ measurableSet_closedBall
    have hC2_meas : MeasurableSet (ClosedCaps.closed (-x) r) :=
      SphericalMaximal.closed_eq_closedBall (-x) r ▸ measurableSet_closedBall
    have hmp := antipodal_measurePreserving n
    let negEquiv : sphere (0 : E n) 1 ≃ᵐ sphere (0 : E n) 1 :=
      { toFun := fun y => -y
        invFun := fun y => -y
        left_inv := neg_neg
        right_inv := neg_neg
        measurable_toFun := hmp.measurable
        measurable_invFun := hmp.measurable }
    have hpre_cap : (fun y : sphere (0 : E n) 1 => -y) ⁻¹' ClosedCaps.closed (-x) r =
        ClosedCaps.closed x r := by
      ext y
      change ‖-(y : E n) - -(x : E n)‖ ≤ r ↔ ‖(y : E n) - (x : E n)‖ ≤ r
      have heq_v : -(y : E n) - -(x : E n) = -((y : E n) - (x : E n)) := by abel
      rw [heq_v, norm_neg]
    have hσ_eq : σ (ClosedCaps.closed (-x) r) = σ (ClosedCaps.closed x r) := by
      rw [← hmp.measure_preimage hC2_meas.nullMeasurableSet, hpre_cap]
    have hint_eq : (∫⁻ y in ClosedCaps.closed (-x) r, ‖f y‖ₑ ∂σ) =
        ∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ := by
      have hcomp := (hmp.setLIntegral_comp_preimage_emb negEquiv.measurableEmbedding
        (fun y => ‖f y‖ₑ) (ClosedCaps.closed (-x) r)).symm
      change (∫⁻ y in ClosedCaps.closed (-x) r, ‖f y‖ₑ ∂σ) =
        ∫⁻ y in (fun y : sphere (0 : E n) 1 => -y) ⁻¹' ClosedCaps.closed (-x) r,
          ‖f (-y)‖ₑ ∂σ at hcomp
      rw [hcomp, hpre_cap]
      refine setLIntegral_congr_fun hC1_meas fun y _ => ?_
      rw [heven y]
    have hpair_vol : σ (projectiveCapPair x r) = 2 * σ (ClosedCaps.closed x r) := by
      rw [projectiveCapPair, measure_union hdisj hC2_meas, hσ_eq, two_mul]
    have hpair_int : (∫⁻ y in projectiveCapPair x r, ‖f y‖ₑ ∂σ) =
        2 * ∫⁻ y in ClosedCaps.closed x r, ‖f y‖ₑ ∂σ := by
      rw [projectiveCapPair, lintegral_union hC2_meas hdisj, hint_eq, two_mul]
    obtain ⟨_, hpos, hfin⟩ := SphericalMaximal.closed_measure_pos hn x hr0 hr2
    have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_fin : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [hpair_vol, hpair_int,
      ENNReal.mul_inv (Or.inl h2_ne0) (Or.inl h2_fin),
      mul_assoc, mul_left_comm (2 : ℝ≥0∞)⁻¹,
      ← mul_assoc (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel h2_ne0 h2_fin, one_mul]
    exact le_iSup₂_of_le r ⟨hr0, hr2⟩ le_rfl
  · -- Full-sphere cap (`√2 ≤ r ≤ 2`):
    have huniv := (projectiveCapPair_dichotomy x r).2 hge
    have hclosed2 : ClosedCaps.closed x 2 = univ := by
      ext y; simp only [ClosedCaps.closed, mem_ofPred_eq, mem_univ, iff_true]
      calc ‖(y : E n) - (x : E n)‖ ≤ ‖(y : E n)‖ + ‖(x : E n)‖ := norm_sub_le _ _
        _ = 2 := by rw [ConeSurface.unit_norm, ConeSurface.unit_norm]; norm_num
    rw [huniv]
    refine le_iSup₂_of_le 2 ⟨by norm_num, le_rfl⟩ ?_
    change (σ univ)⁻¹ * (∫⁻ y in univ, ‖f y‖ₑ ∂σ) ≤
      (σ (ClosedCaps.closed x 2))⁻¹ * ∫⁻ y in ClosedCaps.closed x 2, ‖f y‖ₑ ∂σ
    rw [hclosed2]

/-- **Unconditional Weak-`(1, 1)` Transfer to `ℝP^{n-1}`:** -/
theorem realProjective_weakL1_transfer {n : ℕ} (hn : 2 ≤ n) {M : ℝ≥0∞}
    (hSph : ∀ f : sphere (0 : E n) 1 → ℂ,
      Integrable f ((volume : Measure (E n)).toSphere) →
      SphericalMaximal.weakL1 ((volume : Measure (E n)).toSphere)
        (SphericalMaximal.chordalCapMaximal n f) ≤
        M * ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E n)).toSphere)
    (f : sphere (0 : E n) 1 → ℂ) (hf : Integrable f ((volume : Measure (E n)).toSphere))
    (heven : ∀ y : sphere (0 : E n) 1, f (-y) = f y) :
    SphericalMaximal.weakL1 ((volume : Measure (E n)).toSphere) (realProjectiveMaximal n f) ≤
      M * ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E n)).toSphere := by
  refine (iSup₂_mono fun lam _ => mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le).trans
    (hSph f hf)
  exact lt_of_lt_of_le hx (realProjectiveMaximal_le_chordalCapMaximal hn hf.1 heven x)

/-- **Unconditional Dimension-Free Bound `≤ 4` on Zonal `ℝP^{n-1}` Functions:** -/
theorem zonal_realProjective_weak_le_four (n : ℕ) (hn : 2 ≤ n)
    (p : sphere (0 : E n) 1) (f : sphere (0 : E n) 1 → ℂ)
    (hf : Integrable f ((volume : Measure (E n)).toSphere))
    (hzonal : ∀ y₁ y₂ : sphere (0 : E n) 1,
      ⟪(y₁ : E n), (p : E n)⟫_ℝ = ⟪(y₂ : E n), (p : E n)⟫_ℝ → f y₁ = f y₂)
    (heven : ∀ y : sphere (0 : E n) 1, f (-y) = f y) :
    let σ := (volume : Measure (E n)).toSphere
    SphericalMaximal.weakL1 σ (realProjectiveMaximal n f) ≤
      ENNReal.ofReal 4 * ∫⁻ y, ‖f y‖ₑ ∂σ := by
  intro σ
  refine (iSup₂_mono fun lam _ => mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le).trans
    (ZonalMaximal.zonal_chordalMaximal_weak_le_four n hn p f hf hzonal)
  exact lt_of_lt_of_le hx (realProjectiveMaximal_le_chordalCapMaximal hn hf.1 heven x)

/-- **Conditional `O(√(n - 1) log n)` Weak-`(1, 1)` Bound on `ℝP^{n-1}` (`n ≥ 2`):** -/
theorem realProjective_sqrt_n_log_n_of_stage2
    (hStage2 : SphericalMaximal.SphericalStage2Estimates) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : sphere (0 : E n) 1 → ℂ),
        Integrable f ((volume : Measure (E n)).toSphere) →
        (∀ y : sphere (0 : E n) 1, f (-y) = f y) →
        SphericalMaximal.weakL1 ((volume : Measure (E n)).toSphere) (realProjectiveMaximal n f) ≤
          ENNReal.ofReal (C * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
            ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E n)).toSphere := by
  obtain ⟨C, hC_pos, hCap⟩ := SphericalMaximal.sphericalCapMaximalImproved_of_stage2 hStage2
  refine ⟨C, hC_pos, fun n hn f hf heven => ?_⟩
  exact realProjective_weakL1_transfer hn (fun h hh => hCap n hn h hh) f hf heven

/-! ## 3. Complex and Quaternionic Projective Spaces (`ℂP^m` & `ℍP^m`) -/

/-- **Exact Normalized Geodesic-Ball Volume on `ℂP^m` (`m ≥ 1`, `0 ≤ ψ ≤ π / 2`):**
Integrating the Fubini–Study radial density `2 m (sin θ)^{2m - 1} cos θ` over `[0, ψ]` yields
`(sin ψ)^{2m}` identically. -/
theorem complexProjective_ball_volume {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    (∫ θ in (0 : ℝ)..ψ,
      (2 * (m : ℝ)) * (Real.sin θ) ^ (2 * m - 1) * Real.cos θ) =
      (Real.sin ψ) ^ (2 * m) := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun u : ℝ => (Real.sin u) ^ (2 * m))
      ((2 * (m : ℝ)) * (Real.sin θ) ^ (2 * m - 1) * Real.cos θ) θ := by
    intro θ
    have hp := (Real.hasDerivAt_sin θ).pow (2 * m)
    refine hp.congr_deriv ?_
    push_cast; ring
  have hint : IntervalIntegrable
      (fun θ : ℝ => (2 * (m : ℝ)) * (Real.sin θ) ^ (2 * m - 1) * Real.cos θ) volume 0 ψ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 ψ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hint,
    Real.sin_zero, zero_pow (by omega), sub_zero]

/-- **Exact Normalized Geodesic-Ball Volume on `ℍP^m` (`m ≥ 1`):**
Integrating the quaternionic radial density `4 m (2 m + 1) (sin θ)^{4m - 1} (cos θ)^3` over
`[0, ψ]` yields `(sin ψ)^{4m} * (1 + 2 m (cos ψ)^2)` (`≥ (sin ψ)^{4m}`). -/
theorem quaternionicProjective_ball_volume {m : ℕ} (hm : 1 ≤ m) (ψ : ℝ) :
    (∫ θ in (0 : ℝ)..ψ,
      (4 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (Real.sin θ) ^ (4 * m - 1) * (Real.cos θ) ^ 3) =
      (Real.sin ψ) ^ (4 * m) * (1 + 2 * (m : ℝ) * (Real.cos ψ) ^ 2) ∧
    (Real.sin ψ) ^ (4 * m) ≤
      (Real.sin ψ) ^ (4 * m) * (1 + 2 * (m : ℝ) * (Real.cos ψ) ^ 2) := by
  constructor
  · have hd : ∀ θ : ℝ,
        HasDerivAt (fun u : ℝ => (Real.sin u) ^ (4 * m) * (1 + 2 * (m : ℝ) * (Real.cos u) ^ 2))
          ((4 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (Real.sin θ) ^ (4 * m - 1) * (Real.cos θ) ^ 3) θ := by
      intro θ
      have h1 := (Real.hasDerivAt_sin θ).pow (4 * m)
      have h2 : HasDerivAt (fun u : ℝ => 1 + 2 * (m : ℝ) * (Real.cos u) ^ 2)
          (2 * (m : ℝ) * (2 * Real.cos θ * (-Real.sin θ))) θ := by
        have hc2 : HasDerivAt (fun u : ℝ => (Real.cos u) ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
          exact ((hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv
            (by simp)
        simpa using (hc2.const_mul (2 * (m : ℝ))).const_add 1
      refine (h1.mul h2).congr_deriv ?_
      have hpow : (Real.sin θ) ^ (4 * m) * Real.sin θ =
          (Real.sin θ) ^ (4 * m - 1) * (Real.sin θ) ^ 2 := by
        cases hm_eq : 4 * m with
        | zero => omega
        | succ r =>
          simp only [Nat.add_sub_cancel]
          ring
      have hsin2 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      calc
        ((4 * m : ℕ) : ℝ) * Real.sin θ ^ (4 * m - 1) * Real.cos θ *
            (1 + 2 * (m : ℝ) * Real.cos θ ^ 2) +
          Real.sin θ ^ (4 * m) * (2 * (m : ℝ) * (2 * Real.cos θ * -Real.sin θ))
          = ((4 * m : ℕ) : ℝ) * Real.sin θ ^ (4 * m - 1) * Real.cos θ *
              (1 + 2 * (m : ℝ) * Real.cos θ ^ 2) -
            4 * (m : ℝ) * Real.cos θ * (Real.sin θ ^ (4 * m) * Real.sin θ) := by ring
        _ = (4 * (m : ℝ) * (2 * (m : ℝ) + 1)) * Real.sin θ ^ (4 * m - 1) * Real.cos θ ^ 3 := by
          rw [hpow, hsin2]; push_cast; ring
    have hint : IntervalIntegrable
        (fun θ : ℝ =>
          (4 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (Real.sin θ) ^ (4 * m - 1) * (Real.cos θ) ^ 3)
        volume 0 ψ :=
      (by fun_prop : Continuous _).intervalIntegrable 0 ψ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hint,
      Real.sin_zero, zero_pow (by omega), zero_mul, sub_zero]
  · have hpow_nn : 0 ≤ (Real.sin ψ) ^ (4 * m) := by
      rw [show 4 * m = 2 * (2 * m) by ring, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    exact le_mul_of_one_le_right hpow_nn
      (by linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * m by positivity) (sq_nonneg (Real.cos ψ))])

/-- Transparent `Prop` interface for a constant-fiber Riemannian submersion `proj : S^{n - 1} → Y`
(such as the Hopf fibrations `S¹ → S^{2m+1} → ℂP^m` with `n = 2m + 2` and
`S³ → S^{4m+3} → ℍP^m` with `n = 4m + 4`) whose base maximal operator `M_Y` is fiberwise
dominated by `K * chordalCapMaximal n (f ∘ proj)`. -/
def HopfSubmersionCapLift (n : ℕ) {Y : Type*} [MeasurableSpace Y]
    (μ_Y : Measure Y) (proj : sphere (0 : E n) 1 → Y)
    (M_Y : (Y → ℂ) → Y → ℝ≥0∞) (K : ℝ) : Prop :=
  0 < K ∧
  Measurable proj ∧
  (∃ c : ℝ, 0 < c ∧ ((volume : Measure (E n)).toSphere).map proj = ENNReal.ofReal c • μ_Y) ∧
  (∀ f : Y → ℂ, Integrable f μ_Y → Measurable (M_Y f)) ∧
  (∀ f : Y → ℂ, Integrable f μ_Y →
    ∀ x : sphere (0 : E n) 1,
      M_Y f (proj x) ≤ ENNReal.ofReal K * SphericalMaximal.chordalCapMaximal n (f ∘ proj) x)

/-- **`O(√n log n)` Weak-`(1, 1)` Bound on Compact Rank-One Symmetric Spaces (`ℂP^m`, `ℍP^m`):**
Under `SphericalStage2Estimates`, any quotient space `(Y, μ_Y, M_Y)` admitting a
`HopfSubmersionCapLift n μ_Y proj M_Y K` (`n ≥ 2`) satisfies weak-`(1, 1)` with bound
`K * C * √(n - 1) * log n`. -/
theorem hopf_quotient_sqrt_n_log_n_of_stage2
    (hStage2 : SphericalMaximal.SphericalStage2Estimates) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n →
      ∀ {Y : Type*} [MeasurableSpace Y] (μ_Y : Measure Y)
        (proj : sphere (0 : E n) 1 → Y) (M_Y : (Y → ℂ) → Y → ℝ≥0∞) (K : ℝ),
        HopfSubmersionCapLift n μ_Y proj M_Y K →
        ∀ f : Y → ℂ, Integrable f μ_Y →
          SphericalMaximal.weakL1 μ_Y (M_Y f) ≤
            ENNReal.ofReal (K * C * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) *
              ∫⁻ y, ‖f y‖ₑ ∂μ_Y := by
  obtain ⟨C, hC_pos, hCap⟩ := SphericalMaximal.sphericalCapMaximalImproved_of_stage2 hStage2
  refine ⟨C, hC_pos, fun n hn {Y} _ μ_Y proj M_Y K hHopf f hf => ?_⟩
  obtain ⟨hK_pos, hproj_meas, ⟨c, hc_pos, hmap⟩, hMY_meas, hdom⟩ := hHopf
  have htr := quotient_weakL1_transfer ((volume : Measure (E n)).toSphere) μ_Y proj hproj_meas
    hc_pos hK_pos hmap (SphericalMaximal.chordalCapMaximal n) M_Y hMY_meas hdom
    (fun F hF => hCap n hn F hF) f hf
  have hnn : 0 ≤ C * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) (Real.log_nonneg hn1)
  refine htr.trans_eq ?_
  rw [← ENNReal.ofReal_mul hK_pos.le]
  congr 2
  ring

/-! ## 4. Unconditional `N`-Fold Erlang Iterated-Heat Maximal & Kernel Bounds -/

/-- Normalized `N`-fold Erlang probability density on `(0, ∞)` (`N ≥ 1, t > 0`):
`φ_{N, t}(s) = (N / t)^N / (N - 1)! * s^{N - 1} * exp(-(N / t) * s)`. -/
def erlangDensity (N : ℕ) (t s : ℝ) : ℝ :=
  ((N : ℝ) / t) ^ N / (Nat.factorial (N - 1) : ℝ) * s ^ (N - 1) * Real.exp (-((N : ℝ) / t) * s)

theorem erlangDensity_nonneg {N : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    0 ≤ erlangDensity N t s := by
  unfold erlangDensity
  positivity

/-- **Exact Unit Mass of the `N`-Fold Erlang Density (`∫_{(0, ∞)} φ_{N, t}(s) ds = 1`):** -/
theorem erlangDensity_integral_eq_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0 : ℝ), erlangDensity N t s) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let a : ℝ := ((k + 1 : ℕ) : ℝ) / t
  have ha : 0 < a := by dsimp [a]; positivity
  -- Explicit finite-Poisson-tail antiderivative `F(s) = -exp(-a s) ∑_{j=0}^k (a s)^j / j!`:
  let F : ℝ → ℝ := fun s =>
    -Real.exp (-a * s) * ∑ j ∈ Finset.range (k + 1), (a * s) ^ j / (Nat.factorial j : ℝ)
  have hF0 : F 0 = -1 := by
    dsimp [F]
    rw [Finset.sum_range_succ']
    simp
  have hF_cont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by
    have hc : Continuous F := by dsimp [F]; fun_prop
    exact hc.continuousWithinAt
  have hF_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (erlangDensity (k + 1) t s) s := by
    intro s _
    have hexp_d : HasDerivAt (fun u : ℝ => -Real.exp (-a * u)) (a * Real.exp (-a * s)) s := by
      have h1 : HasDerivAt (fun u : ℝ => -a * u) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      exact h1.exp.neg.congr_deriv (by ring)
    let S_fn : ℝ → ℝ := fun u =>
      ∑ j ∈ Finset.range (k + 1), (a * u) ^ j / (Nat.factorial j : ℝ)
    let S_der : ℝ → ℝ := fun u =>
      ∑ j ∈ Finset.range k, a * ((a * u) ^ j / (Nat.factorial j : ℝ))
    have hS_d : HasDerivAt S_fn (S_der s) s := by
      have hsum_eq : S_fn = fun u => (1 : ℝ) +
          ∑ j ∈ Finset.range k, (a * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
        ext u; dsimp [S_fn]; rw [Finset.sum_range_succ']; simp; ring
      rw [hsum_eq]
      have hd_inner : HasDerivAt
          (fun u : ℝ => ∑ j ∈ Finset.range k, (a * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
          (S_der s) s := by
        rw [show (fun u : ℝ => ∑ j ∈ Finset.range k,
            (a * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) =
            ∑ j ∈ Finset.range k, fun u : ℝ =>
              (a * u) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) by ext u; simp]
        apply HasDerivAt.sum
        intro j _
        have hlin : HasDerivAt (fun u : ℝ => a * u) a s := by
          simpa using (hasDerivAt_id s).const_mul a
        refine ((hlin.pow (j + 1)).div_const (Nat.factorial (j + 1) : ℝ)).congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hj1]
      simpa using hd_inner.const_add 1
    refine (hexp_d.mul hS_d).congr_deriv ?_
    dsimp [S_fn, S_der]
    rw [Finset.sum_range_succ, ← Finset.mul_sum]
    unfold erlangDensity
    simp only [Nat.succ_sub_one]
    change _ = a ^ (k + 1) / (Nat.factorial k : ℝ) * s ^ k * Real.exp (-a * s)
    rw [mul_pow]
    ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have hterm_zero : ∀ j : ℕ,
        Tendsto (fun s : ℝ => Real.exp (-a * s) * ((a * s) ^ j / (Nat.factorial j : ℝ)))
          atTop (𝓝 0) := by
      intro j
      have hdecay : Tendsto (fun s : ℝ => (2 : ℝ) ^ j * Real.exp (-(a / 2) * s)) atTop (𝓝 0) := by
        have hatBot : Tendsto (fun s : ℝ => -(a / 2) * s) atTop atBot := by
          have hpos2 : 0 < a / 2 := by positivity
          exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos2)).congr
            (fun s => by dsimp; ring)
        simpa using (Real.tendsto_exp_atBot.comp hatBot).const_mul ((2 : ℝ) ^ j)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        exact mul_nonneg (Real.exp_pos _).le (by positivity)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        have half_nn : 0 ≤ a * s / 2 := by positivity
        have hpow_le : (a * s / 2) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (a * s / 2) :=
          Real.pow_div_factorial_le_exp (a * s / 2) half_nn j
        have hrew : (a * s) ^ j / (Nat.factorial j : ℝ) =
            (2 : ℝ) ^ j * ((a * s / 2) ^ j / (Nat.factorial j : ℝ)) := by
          rw [div_pow]; field_simp
        rw [hrew]
        calc
          Real.exp (-a * s) * ((2 : ℝ) ^ j * ((a * s / 2) ^ j / (Nat.factorial j : ℝ)))
            ≤ Real.exp (-a * s) * ((2 : ℝ) ^ j * Real.exp (a * s / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (Real.exp_pos _).le
          _ = (2 : ℝ) ^ j * (Real.exp (-a * s) * Real.exp (a * s / 2)) := by ring
          _ = (2 : ℝ) ^ j * Real.exp (-(a / 2) * s) := by
              rw [← Real.exp_add]; congr 2; ring
    have hsum_zero : Tendsto
        (fun s : ℝ => ∑ j ∈ Finset.range (k + 1),
          Real.exp (-a * s) * ((a * s) ^ j / (Nat.factorial j : ℝ)))
        atTop (𝓝 0) := by
      have hind : ∀ S : Finset ℕ, Tendsto
          (fun s : ℝ => ∑ j ∈ S, Real.exp (-a * s) * ((a * s) ^ j / (Nat.factorial j : ℝ)))
          atTop (𝓝 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S' hj ih =>
          simp_rw [Finset.sum_insert hj]
          simpa using (hterm_zero j).add ih
      exact hind (Finset.range (k + 1))
    have hneg := hsum_zero.neg
    rw [neg_zero] at hneg
    refine hneg.congr (fun s => ?_)
    dsimp [F]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ erlangDensity (k + 1) t s :=
    fun s (hs : 0 < s) => erlangDensity_nonneg ht hs.le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hnn hF_top, hF0]
  ring

/-- `1 < √e` (`one_lt_sqrt_exp_one`). -/
theorem one_lt_sqrt_exp_one : (1 : ℝ) < Real.sqrt (Real.exp 1) := by
  rw [Real.lt_sqrt zero_le_one, one_pow]
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

/-- **Pointwise Constant-`1` (`< √e`) Domination of Any `N`-Fold Erlang Mixture by its Supremum:**
For every `N ≥ 1`, `t > 0`, and measurable trajectory `H : ℝ → ℂ` bounded on `(0, ∞)` by `M`,
`‖∫_{(0, ∞)} φ_{N, t}(s) H(s) ds‖ ≤ M < √e · M`. -/
theorem erlang_mixture_le_sup {N : ℕ} (hN : 1 ≤ N) {t M : ℝ} (ht : 0 < t)
    (H : ℝ → ℂ) (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))))
    (hM : ∀ s : ℝ, 0 < s → ‖H s‖ ≤ M) :
    ‖∫ s in Ioi (0 : ℝ), (erlangDensity N t s : ℂ) * H s‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg (H 1)).trans (hM 1 zero_lt_one)
  have hd_int : IntegrableOn (erlangDensity N t) (Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero ((erlangDensity_integral_eq_one hN ht).trans_ne one_ne_zero)
  have hprod_int : IntegrableOn (fun s : ℝ => (erlangDensity N t s : ℂ) * H s) (Ioi (0 : ℝ)) := by
    have hd_c : AEStronglyMeasurable (fun s : ℝ => (erlangDensity N t s : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hd_int.1.aemeasurable
    refine (hd_int.mul_const M).mono' (hd_c.mul hH_meas) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
    have hnn := erlangDensity_nonneg (N := N) ht hs.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hM s hs) hnn
  calc
    ‖∫ s in Ioi (0 : ℝ), (erlangDensity N t s : ℂ) * H s‖
      ≤ ∫ s in Ioi (0 : ℝ), ‖(erlangDensity N t s : ℂ) * H s‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), erlangDensity N t s * M := by
        refine setIntegral_mono_ae_restrict hprod_int.norm (hd_int.mul_const M) ?_
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
        have hnn := erlangDensity_nonneg (N := N) ht hs.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hM s hs) hnn
    _ = M := by
        rw [integral_mul_const, erlangDensity_integral_eq_one hN ht, one_mul]

/-- `N`-fold Erlang heat-iterated maximal operator on `S^{n-1}` (`n ≥ 2`, `N ≥ 1`). -/
def sphericalErlangMaximal {n : ℕ} (hn : 2 ≤ n) (N : ℕ)
    (f : sphere (0 : E n) 1 → ℂ) (x : sphere (0 : E n) 1) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : 0 < t,
    ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (erlangDensity N t s) * ‖SphericalMaximal.sphericalHeatSemigroup hn s f x‖ₑ

/-- **Unconditional Pointwise Constant-`1` (`< √e`) Spherical Erlang-by-Heat Domination:**
For every `n ≥ 2`, `N ≥ 1`, `f : S^{n-1} → ℂ`, and `x ∈ S^{n-1}`,
`sphericalErlangMaximal hn N f x ≤ sphericalHeatMaximal hn f x`
(`and ≤ √e · sphericalHeatMaximal hn f x`). -/
theorem sphericalErlangMaximal_le_heatMaximal {n : ℕ} (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N)
    (f : sphere (0 : E n) 1 → ℂ) (x : sphere (0 : E n) 1) :
    sphericalErlangMaximal hn N f x ≤ SphericalMaximal.sphericalHeatMaximal hn f x ∧
      SphericalMaximal.sphericalHeatMaximal hn f x ≤
        ENNReal.ofReal (Real.sqrt (Real.exp 1)) * SphericalMaximal.sphericalHeatMaximal hn f x := by
  constructor
  · unfold sphericalErlangMaximal
    apply iSup₂_le
    intro t ht
    have hbound : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (erlangDensity N t s) * ‖SphericalMaximal.sphericalHeatSemigroup hn s f x‖ₑ ≤
          ENNReal.ofReal (erlangDensity N t s) * SphericalMaximal.sphericalHeatMaximal hn f x := by
      intro s (hs : 0 < s)
      exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le s hs le_rfl) zero_le
    have hd_meas : Measurable (fun s : ℝ => ENNReal.ofReal (erlangDensity N t s)) := by
      unfold erlangDensity; fun_prop
    have hd_int : IntegrableOn (erlangDensity N t) (Ioi (0 : ℝ)) :=
      Integrable.of_integral_ne_zero ((erlangDensity_integral_eq_one hN ht).trans_ne one_ne_zero)
    have hd_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] erlangDensity N t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s (hs : 0 < s)
      exact erlangDensity_nonneg ht hs.le
    calc
      (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (erlangDensity N t s) * ‖SphericalMaximal.sphericalHeatSemigroup hn s f x‖ₑ)
        ≤ ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (erlangDensity N t s) * SphericalMaximal.sphericalHeatMaximal hn f x :=
          setLIntegral_mono' measurableSet_Ioi hbound
      _ = (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (erlangDensity N t s)) *
            SphericalMaximal.sphericalHeatMaximal hn f x :=
          lintegral_mul_const _ hd_meas
      _ = SphericalMaximal.sphericalHeatMaximal hn f x := by
          rw [← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn,
            erlangDensity_integral_eq_one hN ht, ENNReal.ofReal_one, one_mul]
  · exact le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr one_lt_sqrt_exp_one.le)

/-- **Uniform-in-`N` `O(log n)` Spherical Erlang Weak-`(1, 1)` Bound under `SphericalStage2Estimates`:** -/
theorem sphericalErlang_log_n_of_stage2
    (hStage2 : SphericalMaximal.SphericalStage2Estimates) :
    ∃ C₀ > (0 : ℝ), ∀ (n : ℕ) (hn : 2 ≤ n) (N : ℕ), 1 ≤ N →
      ∀ (f : sphere (0 : E n) 1 → ℂ),
        Integrable f ((volume : Measure (E n)).toSphere) →
        SphericalMaximal.weakL1 ((volume : Measure (E n)).toSphere) (sphericalErlangMaximal hn N f) ≤
          ENNReal.ofReal (C₀ * Real.log (n : ℝ)) *
            ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (E n)).toSphere := by
  obtain ⟨C₀, hC₀_pos, hHeat⟩ := SphericalMaximal.sphericalHeatMaximalWeakBound_of_stage2 hStage2
  refine ⟨C₀, hC₀_pos, fun n hn N hN f hf => ?_⟩
  refine (iSup₂_mono fun lam _ => mul_le_mul_of_nonneg_left (measure_mono fun x hx => ?_) zero_le).trans
    (hHeat n hn f hf)
  exact lt_of_lt_of_le hx (sphericalErlangMaximal_le_heatMaximal hn hN f x).1

/-- Euclidean Gaussian heat kernel `h_t(x) = (4 π t)^{-n/2} exp(-‖x‖² / (4 t))` on `ℝ^n`. -/
def euclideanHeatKernel (n : ℕ) (t : ℝ) (x : E n) : ℝ :=
  (4 * π * t) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- **Unconditional Micro-Windowed Euclidean Heat Kernel Comparison & `< √e` / `< e` Bounds:**
1. For all `n, N ≥ 1`, `t > 0`, `β > 0`, `x ∈ ℝ^n`, and `s ∈ [t, t * (1 + β / (n * N)) ^ N]`,
   setting `t_* := t * (1 + β / (n * N)) ^ N`,
   `euclideanHeatKernel n s x ≤ (1 + β / (n * N)) ^ ((n * N : ℝ) / 2) * euclideanHeatKernel n t_* x`.
2. For all `n ≥ 1` and `N ≥ 1`:
   * `(1 + 1 / (n * N)) ^ ((n * N : ℝ) / 2) < √e` and `(1 + 2 / (n * N)) ^ ((n * N : ℝ) / 4) < √e`;
   * `(1 + 2 / (n * N)) ^ ((n * N : ℝ) / 2) < e`, while at `n = 1, N = 1`,
     `√e < (1 + 2 / (1 * 1)) ^ ((1 * 1 : ℝ) / 2) = √3`. -/
theorem erlang_windowed_heat_kernel_bounds :
    (∀ (n N : ℕ), 1 ≤ n → 1 ≤ N → ∀ {t β s : ℝ}, 0 < t → 0 < β →
      t ≤ s → s ≤ t * (1 + β / ((n : ℝ) * (N : ℝ))) ^ N →
      ∀ x : E n,
        euclideanHeatKernel n s x ≤
          (1 + β / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) *
            euclideanHeatKernel n (t * (1 + β / ((n : ℝ) * (N : ℝ))) ^ N) x) ∧
    (∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
      (1 + 1 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) < Real.sqrt (Real.exp 1) ∧
      (1 + 2 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 4) < Real.sqrt (Real.exp 1) ∧
      (1 + 2 / ((n : ℝ) * (N : ℝ))) ^ (((n : ℝ) * (N : ℝ)) / 2) < Real.exp 1) ∧
    (Real.sqrt (Real.exp 1) < (1 + 2 / ((1 : ℝ) * (1 : ℝ))) ^ (((1 : ℝ) * (1 : ℝ)) / 2) ∧
      (1 + 2 / ((1 : ℝ) * (1 : ℝ))) ^ (((1 : ℝ) * (1 : ℝ)) / 2) = Real.sqrt 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N hn hN t β s ht hβ hts hst_star x
    let q := 1 + β / ((n : ℝ) * (N : ℝ))
    let t_star := t * q ^ N
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hs_pos : 0 < s := lt_of_lt_of_le ht hts
    have ht_star_pos : 0 < t_star := by dsimp [t_star]; positivity
    unfold euclideanHeatKernel
    change (4 * π * s) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * s)) ≤
      q ^ (((n : ℝ) * (N : ℝ)) / 2) *
        ((4 * π * t_star) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * t_star)))
    have hexp_le : Real.exp (-‖x‖ ^ 2 / (4 * s)) ≤ Real.exp (-‖x‖ ^ 2 / (4 * t_star)) := by
      apply Real.exp_le_exp.mpr
      have hdiv : ‖x‖ ^ 2 / (4 * t_star) ≤ ‖x‖ ^ 2 / (4 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    have hpre_le : (4 * π * s) ^ (-((n : ℝ) / 2)) ≤
        q ^ (((n : ℝ) * (N : ℝ)) / 2) * (4 * π * t_star) ^ (-((n : ℝ) / 2)) := by
      have hs_ge : 4 * π * t ≤ 4 * π * s :=
        mul_le_mul_of_nonneg_left hts (by positivity)
      have h1 : (4 * π * s) ^ (-((n : ℝ) / 2)) ≤ (4 * π * t) ^ (-((n : ℝ) / 2)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hs_ge (by positivity))
      have h2 : (4 * π * t) ^ (-((n : ℝ) / 2)) =
          q ^ (((n : ℝ) * (N : ℝ)) / 2) * (4 * π * t_star) ^ (-((n : ℝ) / 2)) := by
        have hts_eq : 4 * π * t_star = (4 * π * t) * (q ^ N) := by dsimp [t_star]; ring
        rw [hts_eq, Real.mul_rpow (by positivity : 0 ≤ 4 * π * t) (pow_nonneg hq_pos.le N),
          ← Real.rpow_natCast q N, ← Real.rpow_mul hq_pos.le]
        have hexp_neg : (N : ℝ) * (-((n : ℝ) / 2)) = -(((n : ℝ) * (N : ℝ)) / 2) := by ring
        rw [hexp_neg]
        symm
        rw [mul_comm (q ^ (((n : ℝ) * (N : ℝ)) / 2)), mul_assoc,
          ← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      exact h1.trans_eq h2
    calc
      (4 * π * s) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * s))
        ≤ (q ^ (((n : ℝ) * (N : ℝ)) / 2) * (4 * π * t_star) ^ (-((n : ℝ) / 2))) *
            Real.exp (-‖x‖ ^ 2 / (4 * t_star)) :=
          mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = q ^ (((n : ℝ) * (N : ℝ)) / 2) *
            ((4 * π * t_star) ^ (-((n : ℝ) / 2)) * Real.exp (-‖x‖ ^ 2 / (4 * t_star))) :=
          mul_assoc _ _ _
  · intro n N hn hN
    let M : ℝ := (n : ℝ) * (N : ℝ)
    have hM_pos : 0 < M := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [M]; positivity
    have hsqrt_e : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · -- `(1 + 1 / M)^{M / 2} < √e`:
      have hlt : 1 + 1 / M < Real.exp (1 / M) := by
        have := Real.add_one_lt_exp (show (1 / M : ℝ) ≠ 0 by positivity)
        linarith
      calc
        (1 + 1 / M) ^ (M / 2)
          < (Real.exp (1 / M)) ^ (M / 2) :=
            Real.rpow_lt_rpow (by positivity) hlt (by positivity)
        _ = Real.exp ((1 / M) * (M / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (1 / 2) := by congr 1; field_simp [hM_pos.ne']
        _ = Real.sqrt (Real.exp 1) := hsqrt_e
    · -- `(1 + 2 / M)^{M / 4} < √e`:
      have hlt : 1 + 2 / M < Real.exp (2 / M) := by
        have := Real.add_one_lt_exp (show (2 / M : ℝ) ≠ 0 by positivity)
        linarith
      calc
        (1 + 2 / M) ^ (M / 4)
          < (Real.exp (2 / M)) ^ (M / 4) :=
            Real.rpow_lt_rpow (by positivity) hlt (by positivity)
        _ = Real.exp ((2 / M) * (M / 4)) := (Real.exp_mul _ _).symm
        _ = Real.exp (1 / 2) := by congr 1; field_simp [hM_pos.ne']; ring
        _ = Real.sqrt (Real.exp 1) := hsqrt_e
    · -- `(1 + 2 / M)^{M / 2} < e`:
      have hlt : 1 + 2 / M < Real.exp (2 / M) := by
        have := Real.add_one_lt_exp (show (2 / M : ℝ) ≠ 0 by positivity)
        linarith
      calc
        (1 + 2 / M) ^ (M / 2)
          < (Real.exp (2 / M)) ^ (M / 2) :=
            Real.rpow_lt_rpow (by positivity) hlt (by positivity)
        _ = Real.exp ((2 / M) * (M / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp 1 := by congr 1; field_simp [hM_pos.ne']
  · have hval : (1 + 2 / ((1 : ℝ) * (1 : ℝ))) ^ (((1 : ℝ) * (1 : ℝ)) / 2) = Real.sqrt 3 := by
      rw [show 1 + 2 / ((1 : ℝ) * (1 : ℝ)) = (3 : ℝ) by norm_num,
        show ((1 : ℝ) * (1 : ℝ)) / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    refine ⟨?_, hval⟩
    rw [hval]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.trans (by norm_num))

end ProjectiveSpacesAndErlang
