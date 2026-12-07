import HartogsSzegoParity.Hartogs2D

/-!
# Fat Hartogs Triangles `bℍ_{(k)} ⊂ ℂ²` (`k ≥ 1`): Parity-Alternating `L^p` Range & Endpoints

This module formalizes Theorem 3.2 on the topological boundary `bℍ_{(k)} = E_{1,k} ∪ E_{2,k}` of the
power-generalized ("fat") Hartogs triangle `ℍ_{(k)} = {(z₁, z₂) ∈ ℂ² : |z₁|^k < |z₂| < 1}` (`k ≥ 1`)
for BOTH the rational-moment model measure `dσ_{(k)}` and the exact 3-dimensional Euclidean
Hausdorff hypersurface area measure `dℋ³|_{bℍ_{(k)}}`:

1. **Global Measure Commensurability (`eq. (3.13)`):**
   `dσ_{(k)} ≤ dℋ³ ≤ √(1 + k²) · dσ_{(k)}` as measures on `ℂ × ℂ`.
2. **Complete Orthogonal Laurent Lattice `ℒ_{(k)}` (`eq. (3.14)`):**
   * Exact `L²(dμ)` membership equivalence for both `dμ ∈ {dσ_{(k)}, dℋ³}`:
     `∫⁻ z, ‖z₁^m z₂^n‖ₑ^2 ∂μ < ⊤ ↔ -m_k ≤ m + k n`, where `m_k = ⌊(k + 1) / 2⌋`.
   * Exact `dσ_{(k)}` squared norm `4π² (1 / (2m + 2kn + k + 2) + 1 / (2m + 2))`.
   * Attainment of the minimum `k`-weighted homogeneous degree `-m_k` by
     `ψ_min^{(k)}(z) = z₁^{⌊k / 2⌋} z₂⁻¹`, pairwise angular orthogonality of distinct modes, and
     boundary expulsion of `z₂⁻¹` (`∫⁻ |z₂|⁻² dμ = ⊤`) for all `k ≥ 2` (in particular at `k = 2`).
3. **100% Unconditional Even/Odd Parity Alternation (`eqs. (3.15)–(3.16)`):**
   Relative to Edholm & McNeal's bulk Bergman range `((2k + 2)/(k + 2), (2k + 2)/k)`, the boundary
   Szegő range `(p_-(k), p_+(k)) = ((k + 2)/(k + 2 - m_k), (k + 2)/m_k)` is:
   * **Strictly narrower** for every odd `k ≥ 1`:
     `(2k + 2)/(k + 2) < p_-(k) = (2k + 4)/(k + 3)` and `p_+(k) = (2k + 4)/(k + 1) < (2k + 2)/k`;
   * **Strictly wider** for every even `k ≥ 2`:
     `p_-(k) = (2k + 4)/(k + 4) < (2k + 2)/(k + 2)` and `(2k + 2)/k < p_+(k) = (2k + 4)/k`;
   * Widening from `(3/2, 3)` at `k = 1` to `(4/3, 4)` at `k = 2`.
4. **Sharp Two-Sided Endpoint Blow-Up, Unboundedness Outside `(p_-(k), p_+(k))`, Weak-`(p_-(k), p_-(k))`
   Failure, and Critical Zygmund–Orlicz Threshold `β_crit(k) = m_k / (k + 2 - m_k)`:**
   Proved unconditionally for EVERY measure `μ` commensurate with `dσ_{(k)}` (hence simultaneously
   for both `dσ_{(k)}` and Euclidean `dℋ³`), together with matching Marcinkiewicz upper bounds and
   Lorentz `L^{p_-(k), 1}(μ) → L^{p_-(k)}(μ)` boundedness from `L²` contractivity and the upper
   weak-type `(p_+(k), p_+(k))` hypothesis.
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal Topology ComplexConjugate

namespace HartogsSzegoParity

/-! ## 1. Exponent Definitions and 100% Unconditional Even/Odd Parity Alternation -/

/-- Minimum negated `k`-weighted homogeneous degree `m_k = ⌊(k + 1) / 2⌋` in `H²(bℍ_{(k)})`. -/
def fatMinDeg (k : ℕ) : ℕ :=
  (k + 1) / 2

/-- Lower Szegő `L^p` endpoint `p_-(k) = (k + 2) / (k + 2 - m_k)` on `bℍ_{(k)}`. -/
def fatPMinus (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) / ((k : ℝ) + 2 - (fatMinDeg k : ℝ))

/-- Upper Szegő `L^p` endpoint `p_+(k) = (k + 2) / m_k` on `bℍ_{(k)}`. -/
def fatPPlus (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) / (fatMinDeg k : ℝ)

/-- Critical Zygmund–Orlicz exponent `β_crit(k) = p_-(k) - 1 = m_k / (k + 2 - m_k)` on `bℍ_{(k)}`. -/
def fatBetaCrit (k : ℕ) : ℝ :=
  (fatMinDeg k : ℝ) / ((k : ℝ) + 2 - (fatMinDeg k : ℝ))

theorem fatMinDeg_pos {k : ℕ} (hk : 1 ≤ k) : 0 < fatMinDeg k := by
  unfold fatMinDeg; omega

theorem fatMinDeg_le {k : ℕ} : fatMinDeg k ≤ k := by
  unfold fatMinDeg; omega

theorem fatExponents_basic {k : ℕ} (hk : 1 ≤ k) :
    (1 < fatPMinus k ∧ fatPMinus k < 2) ∧
    2 < fatPPlus k ∧
    fatPMinus k = fatPPlus k / (fatPPlus k - 1) ∧
    fatBetaCrit k = 1 / (fatPPlus k - 1) := by
  have hm_pos_nat : 0 < fatMinDeg k := fatMinDeg_pos hk
  have hm_pos : (0 : ℝ) < (fatMinDeg k : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have h2m_le : 2 * fatMinDeg k ≤ k + 1 := by unfold fatMinDeg; omega
  have h2m_real : 2 * (fatMinDeg k : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h2m_le
  have hden_pos : 0 < (k : ℝ) + 2 - (fatMinDeg k : ℝ) := by linarith
  have hp_plus_gt2 : 2 < fatPPlus k := by
    unfold fatPPlus
    rw [lt_div_iff₀ hm_pos]
    linarith
  have hp_minus_gt1 : 1 < fatPMinus k := by
    unfold fatPMinus
    rw [one_lt_div hden_pos]
    linarith
  have hp_minus_lt2 : fatPMinus k < 2 := by
    unfold fatPMinus
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hp_pm1 : 0 < fatPPlus k - 1 := by linarith
  refine ⟨⟨hp_minus_gt1, hp_minus_lt2⟩, hp_plus_gt2, ?_, ?_⟩
  · unfold fatPMinus fatPPlus
    field_simp [hm_pos.ne', hden_pos.ne', hp_pm1.ne']
  · unfold fatBetaCrit fatPPlus
    field_simp [hm_pos.ne', hden_pos.ne', hp_pm1.ne']

/-- **Theorem 3.2(2) — Unconditional Even/Odd Parity Alternation Against Bulk Bergman:**
1. For every **odd** `k ≥ 1`, `(p_-(k), p_+(k)) = ((2k + 4)/(k + 3), (2k + 4)/(k + 1))` is
   **strictly narrower** than Edholm & McNeal's bulk Bergman range `((2k + 2)/(k + 2), (2k + 2)/k)`.
2. For every **even** `k ≥ 2`, `(p_-(k), p_+(k)) = ((2k + 4)/(k + 4), (2k + 4)/k)` is
   **strictly wider** than Edholm & McNeal's bulk Bergman range `((2k + 2)/(k + 2), (2k + 2)/k)`.
3. From `k = 1` to `k = 2`, the boundary Szegő `L^p` range strictly widens from `(3/2, 3)` to `(4/3, 4)`. -/
theorem fatHartogs_parity_alternation :
    (∀ {k : ℕ}, 1 ≤ k → Odd k →
      fatPMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 3) ∧
      fatPPlus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 1) ∧
      (2 * (k : ℝ) + 2) / ((k : ℝ) + 2) < fatPMinus k ∧
      fatPPlus k < (2 * (k : ℝ) + 2) / (k : ℝ)) ∧
    (∀ {k : ℕ}, 2 ≤ k → Even k →
      fatPMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 4) ∧
      fatPPlus k = (2 * (k : ℝ) + 4) / (k : ℝ) ∧
      fatPMinus k < (2 * (k : ℝ) + 2) / ((k : ℝ) + 2) ∧
      (2 * (k : ℝ) + 2) / (k : ℝ) < fatPPlus k) ∧
    (fatPMinus 1 = 3 / 2 ∧ fatPPlus 1 = 3 ∧
      fatPMinus 2 = 4 / 3 ∧ fatPPlus 2 = 4 ∧
      fatPMinus 2 < fatPMinus 1 ∧ fatPPlus 1 < fatPPlus 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk ⟨j, hj⟩
    have hm_eq : fatMinDeg k = j + 1 := by unfold fatMinDeg; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_real : (fatMinDeg k : ℝ) = ((k : ℝ) + 1) / 2 := by
      rw [hm_eq, hj]; push_cast; ring
    have hpm : fatPMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 3) := by
      unfold fatPMinus; rw [hm_real]
      have h1 : (k : ℝ) + 2 - ((k : ℝ) + 1) / 2 ≠ 0 := by linarith
      have h2 : (k : ℝ) + 3 ≠ 0 := by linarith
      rw [div_eq_div_iff h1 h2]; ring
    have hpp : fatPPlus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 1) := by
      unfold fatPPlus; rw [hm_real]
      have h1 : ((k : ℝ) + 1) / 2 ≠ 0 := by linarith
      have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    refine ⟨hpm, hpp, ?_, ?_⟩
    · rw [hpm, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [hpp, div_lt_div_iff₀ (by positivity) hk_pos]; nlinarith
  · intro k hk ⟨j, hj⟩
    have hm_eq : fatMinDeg k = j := by unfold fatMinDeg; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_real : (fatMinDeg k : ℝ) = (k : ℝ) / 2 := by
      rw [hm_eq, hj]; push_cast; ring
    have hpm : fatPMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 4) := by
      unfold fatPMinus; rw [hm_real]
      have h1 : (k : ℝ) + 2 - (k : ℝ) / 2 ≠ 0 := by linarith
      have h2 : (k : ℝ) + 4 ≠ 0 := by linarith
      rw [div_eq_div_iff h1 h2]; ring
    have hpp : fatPPlus k = (2 * (k : ℝ) + 4) / (k : ℝ) := by
      unfold fatPPlus; rw [hm_real]
      have h1 : (k : ℝ) / 2 ≠ 0 := by linarith
      field_simp [h1, hk_pos.ne']; ring
    refine ⟨hpm, hpp, ?_, ?_⟩
    · rw [hpm, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [hpp, div_lt_div_iff₀ hk_pos hk_pos]; nlinarith
  · unfold fatPMinus fatPPlus fatMinDeg
    norm_num

/-! ## 2. Concrete Boundary Measures `dσ_{(k)}` and Euclidean `dℋ³` on `bℍ_{(k)}` -/

/-- Polar parametrization `(r, θ₁, θ₂) ↦ (r e^{iθ₁}, r^k e^{iθ₂})` of `E_{1,k} = {|z₁|^k = |z₂| < 1}`. -/
def fatParamE1 (k : ℕ) (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
   ((x.1 ^ k : ℝ) : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))

theorem continuous_fatParamE1 (k : ℕ) : Continuous (fatParamE1 k) := by
  unfold fatParamE1; fun_prop

/-- Weighted parameter measure `r^{k+1} dr dθ₁ dθ₂` for `dσ_{(k)}|_{E_{1,k}}`. -/
def fatSigmaBase1 (k : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict hartogs2dParamCube).withDensity (fun x => ENNReal.ofReal (x.1 ^ (k + 1)))

/-- Weighted parameter measure `r^{k+1} √(1 + k² r^{2(k-1)}) dr dθ₁ dθ₂` for `dℋ³|_{E_{1,k}}`. -/
def fatHausdorffBase1 (k : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict hartogs2dParamCube).withDensity
    (fun x => ENNReal.ofReal (x.1 ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1)))))

/-- Rational-moment model measure `dσ_{(k)}` on `bℍ_{(k)} = E_{1,k} ∪ E_{2,k}`. -/
def fatHartogsSigma (k : ℕ) : Measure (ℂ × ℂ) :=
  Measure.map (fatParamE1 k) (fatSigmaBase1 k) + hartogs2dFace2

/-- Exact Euclidean 3-dimensional Hausdorff hypersurface measure `dℋ³|_{bℍ_{(k)}}`. -/
def fatHartogsHausdorff (k : ℕ) : Measure (ℂ × ℂ) :=
  Measure.map (fatParamE1 k) (fatHausdorffBase1 k) + hartogs2dFace2

theorem lintegral_fatHartogsSigma {k : ℕ} {g : ℂ × ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(fatHartogsSigma k) =
      (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ (k + 1)) * g (fatParamE1 k x)) +
      (∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * g (hartogs2dParamE2 x)) := by
  unfold fatHartogsSigma fatSigmaBase1 hartogs2dFace2 hartogs2dBase2
  rw [lintegral_add_measure,
    lintegral_map hg (continuous_fatParamE1 k).measurable,
    lintegral_map hg continuous_hartogs2dParamE2.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_fst.pow_const (k + 1)).ennreal_ofReal
      (show Measurable fun x => g (fatParamE1 k x) from
        hg.comp (continuous_fatParamE1 k).measurable),
    lintegral_withDensity_eq_lintegral_mul _ measurable_fst.ennreal_ofReal
      (show Measurable fun x => g (hartogs2dParamE2 x) from
        hg.comp continuous_hartogs2dParamE2.measurable)]
  rfl

/-- Exact total surface mass of `dσ_{(k)}`: `σ_{(k)}(bℍ_{(k)}) = 4π² / (k + 2) + 2π²`. -/
theorem fatHartogsSigma_univ (k : ℕ) :
    fatHartogsSigma k Set.univ =
      ENNReal.ofReal (4 * Real.pi ^ 2 / ((k : ℝ) + 2) + 2 * Real.pi ^ 2) := by
  have h1 := lintegral_fatHartogsSigma (k := k) (g := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h1
  rw [h1,
    lintegral_hartogs2dParamCube_radial (fun r => ENNReal.ofReal (r ^ (k + 1)))
      (measurable_id.pow_const (k + 1)).ennreal_ofReal,
    lintegral_hartogs2dParamCube_radial (fun r => ENNReal.ofReal r)
      measurable_id.ennreal_ofReal]
  have hrk : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (k + 1)) =
      ENNReal.ofReal (1 / ((k : ℝ) + 2)) := by
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (k + 1)) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((k : ℝ) + 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [← Real.rpow_natCast r (k + 1)]; push_cast; rfl
    rw [hcongr, (lintegral_Ioo_zero_one_rpow (α := (k : ℝ) + 1)).1 (by linarith)]
    congr 1; ring
  have hr1 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    have hcongr : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (1 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_; rw [Real.rpow_one]
    rw [hcongr, (lintegral_Ioo_zero_one_rpow (α := 1)).1 (by norm_num)]; norm_num
  rw [hrk, hr1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

instance isFiniteMeasure_fatHartogsSigma (k : ℕ) : IsFiniteMeasure (fatHartogsSigma k) :=
  ⟨by rw [fatHartogsSigma_univ]; exact ENNReal.ofReal_lt_top⟩

/-- **Global Measure Commensurability (`eq. (3.13)`):**
`dσ_{(k)} ≤ dℋ³ ≤ √(1 + k²) · dσ_{(k)}` across all measurable sets and integrals on `ℂ × ℂ`. -/
theorem fatHartogs_measure_commensurable (k : ℕ) :
    fatHartogsSigma k ≤ fatHartogsHausdorff k ∧
      fatHartogsHausdorff k ≤ ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) • fatHartogsSigma k := by
  have hsq_ge1 : 1 ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)])
  have hbase_lo : fatSigmaBase1 k ≤ fatHausdorffBase1 k := by
    refine Measure.le_iff.mpr fun s hs => ?_
    unfold fatSigmaBase1 fatHausdorffBase1
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    refine setLIntegral_mono' (hs.inter measurableSet_hartogs2dParamCube) fun x hx => ?_
    have hr0 : 0 ≤ x.1 := hx.2.1.1.le
    apply ENNReal.ofReal_le_ofReal
    have hge1 : 1 ≤ Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1))) := by
      conv_lhs => rw [← Real.sqrt_one]
      have hnn : 0 ≤ (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1)) :=
        mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      x.1 ^ (k + 1) = x.1 ^ (k + 1) * 1 := (mul_one _).symm
      _ ≤ x.1 ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1))) :=
        mul_le_mul_of_nonneg_left hge1 (pow_nonneg hr0 _)
  have hbase_hi : fatHausdorffBase1 k ≤
      ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) • fatSigmaBase1 k := by
    refine Measure.le_iff.mpr fun s hs => ?_
    unfold fatSigmaBase1 fatHausdorffBase1
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs,
      ← lintegral_const_mul _ (measurable_fst.pow_const (k + 1)).ennreal_ofReal]
    refine setLIntegral_mono' (hs.inter measurableSet_hartogs2dParamCube) fun x hx => ?_
    have hr0 : 0 ≤ x.1 := hx.2.1.1.le
    have hr1 : x.1 ≤ 1 := hx.2.1.2.le
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow_le1 : x.1 ^ (2 * (k - 1)) ≤ 1 := pow_le_one₀ hr0 hr1
    have hle_sq : Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1))) ≤
        Real.sqrt (1 + (k : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (k : ℝ)]
    calc
      x.1 ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1)))
          ≤ x.1 ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hle_sq (pow_nonneg hr0 _)
      _ = Real.sqrt (1 + (k : ℝ) ^ 2) * x.1 ^ (k + 1) := mul_comm _ _
  constructor
  · unfold fatHartogsSigma fatHartogsHausdorff
    exact add_le_add (Measure.map_mono hbase_lo (continuous_fatParamE1 k).measurable) le_rfl
  · refine Measure.le_iff.mpr fun s hs => ?_
    unfold fatHartogsSigma fatHartogsHausdorff
    simp only [smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply, mul_add]
    refine add_le_add ?_ ?_
    · rw [Measure.map_apply (continuous_fatParamE1 k).measurable hs,
        Measure.map_apply (continuous_fatParamE1 k).measurable hs]
      simpa [smul_apply, smul_eq_mul] using hbase_hi (fatParamE1 k ⁻¹' s)
    · calc
        hartogs2dFace2 s = 1 * hartogs2dFace2 s := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) * hartogs2dFace2 s :=
          mul_le_mul_of_nonneg_right (ENNReal.one_le_ofReal.mpr hsq_ge1) zero_le

instance isFiniteMeasure_fatHartogsHausdorff (k : ℕ) : IsFiniteMeasure (fatHartogsHausdorff k) := by
  have hle : fatHartogsHausdorff k Set.univ ≤
      ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) * fatHartogsSigma k Set.univ := by
    simpa [smul_apply, smul_eq_mul] using (fatHartogs_measure_commensurable k).2 Set.univ
  exact ⟨lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (fatHartogsSigma k) Set.univ))⟩

/-! ## 3. Complete Laurent Lattice `ℒ_{(k)}`, Closed-Form Moments, and Expulsion of `z₂⁻¹` -/

/-- Laurent monomial `z₁^m z₂^n` (`m ∈ ℕ`, `n ∈ ℤ`) on `ℂ × ℂ`. -/
def fatMonomial (m : ℕ) (n : ℤ) (z : ℂ × ℂ) : ℂ :=
  z.1 ^ m * z.2 ^ n

private theorem measurable_zpow_complex' (n : ℤ) : Measurable (fun z : ℂ => z ^ n) := by
  cases n with
  | ofNat m => simpa using (continuous_pow m : Continuous fun z : ℂ => z ^ m).measurable
  | negSucc m =>
      have h : (fun z : ℂ => z ^ Int.negSucc m) = fun z : ℂ => (z ^ (m + 1))⁻¹ :=
        funext fun z => zpow_negSucc z m
      rw [h]
      exact ((continuous_pow (m + 1) : Continuous fun z : ℂ => z ^ (m + 1)).measurable).inv

theorem measurable_fatMonomial (m : ℕ) (n : ℤ) : Measurable (fatMonomial m n) := by
  unfold fatMonomial
  have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
  exact (((continuous_pow m : Continuous fun w : ℂ => w ^ m).measurable).comp hfst).mul
    ((measurable_zpow_complex' n).comp hsnd)

theorem norm_fatMonomial_on_E1 {k m : ℕ} {n : ℤ} {x : ℝ × ℝ × ℝ} (hx : x ∈ hartogs2dParamCube) :
    ‖fatMonomial m n (fatParamE1 k x)‖ = x.1 ^ ((m : ℝ) + (k : ℝ) * (n : ℝ)) := by
  have hr0 : 0 < x.1 := hx.1.1
  unfold fatMonomial fatParamE1
  rw [norm_mul, norm_pow, norm_zpow, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k),
    norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one,
    ← Real.rpow_natCast x.1 m, ← Real.rpow_natCast x.1 k,
    ← Real.rpow_intCast (x.1 ^ (k : ℝ)) n, ← Real.rpow_mul hr0.le,
    ← Real.rpow_add hr0]

theorem norm_fatMonomial_on_E2 {m : ℕ} {n : ℤ} {x : ℝ × ℝ × ℝ} (hx : x ∈ hartogs2dParamCube) :
    ‖fatMonomial m n (hartogs2dParamE2 x)‖ = x.1 ^ (m : ℝ) := by
  have hr0 : 0 < x.1 := hx.1.1
  unfold fatMonomial hartogs2dParamE2
  rw [norm_mul, norm_pow, norm_zpow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
    norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, one_zpow, mul_one,
    ← Real.rpow_natCast x.1 m]

/-- **Theorem 3.2(1) — Laurent Lattice `ℒ_{(k)}`, Closed-Form `L²` Norms, Attainment, and Expulsion:**
1. For BOTH `dσ_{(k)}` and Euclidean `dℋ³`, `z₁^m z₂^n ∈ L²(bℍ_{(k)}, dμ)` iff `-m_k ≤ m + k n`.
2. When `-m_k ≤ m + k n`, `‖z₁^m z₂^n‖²_{L²(dσ_{(k)})} = 4π² (1/(2m + 2kn + k + 2) + 1/(2m + 2))`.
3. The minimum `k`-weighted homogeneous degree `-m_k` is attained by `ψ_min^{(k)}(z) = z₁^{⌊k/2⌋} z₂⁻¹`.
4. For every `k ≥ 2` (in particular at `k = 2`), `z₂⁻¹` (`(m, n) = (0, -1)`) has infinite `L²` norm
   under BOTH `dσ_{(k)}` and `dℋ³`. -/
theorem fatHartogs_laurent_lattice_iff_and_norms {k : ℕ} (_hk : 1 ≤ k) :
    (∀ (m : ℕ) (n : ℤ),
      (∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) < ⊤ ↔
        -((fatMinDeg k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n) ∧
      (∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsHausdorff k) < ⊤ ↔
        -((fatMinDeg k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n) ∧
      (-((fatMinDeg k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n →
        ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) =
          ENNReal.ofReal (4 * Real.pi ^ 2 *
            (1 / (2 * (m : ℝ) + 2 * (k : ℝ) * (n : ℝ) + (k : ℝ) + 2) +
              1 / (2 * (m : ℝ) + 2))))) ∧
    (((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) = -((fatMinDeg k : ℤ)) ∧
      0 < ∫⁻ z, ‖fatMonomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) ∧
      ∫⁻ z, ‖fatMonomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) < ⊤ ∧
      ∫⁻ z, ‖fatMonomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsHausdorff k) < ⊤) ∧
    (2 ≤ k →
      ∫⁻ z, ‖fatMonomial 0 (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) = ⊤ ∧
      ∫⁻ z, ‖fatMonomial 0 (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsHausdorff k) = ⊤) := by
  obtain ⟨hcomm_lo, hcomm_hi⟩ := fatHartogs_measure_commensurable k
  have hcore : ∀ (m : ℕ) (n : ℤ),
      (-((fatMinDeg k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n →
        ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) =
          ENNReal.ofReal (4 * Real.pi ^ 2 *
            (1 / (2 * (m : ℝ) + 2 * (k : ℝ) * (n : ℝ) + (k : ℝ) + 2) +
              1 / (2 * (m : ℝ) + 2)))) ∧
      ((m : ℤ) + (k : ℤ) * n < -((fatMinDeg k : ℤ)) →
        ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) = ⊤) := by
    intro m n
    have hm_meas := (measurable_fatMonomial m n).eNorm.pow_const (2 : ℝ)
    set α₁ : ℝ := 2 * (m : ℝ) + 2 * (k : ℝ) * (n : ℝ) + (k : ℝ) + 1
    have he1_congr : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal (x.1 ^ (k + 1)) * ‖fatMonomial m n (fatParamE1 k x)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ α₁) := by
      have hc : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ (k + 1)) * ‖fatMonomial m n (fatParamE1 k x)‖ₑ ^ (2 : ℝ) =
          ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ α₁) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hr0 : 0 < x.1 := hx.1.1
        rw [← ofReal_norm, norm_fatMonomial_on_E1 hx,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num),
          ← Real.rpow_mul hr0.le, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
        congr 1
        rw [← Real.rpow_natCast x.1 (k + 1), ← Real.rpow_add hr0]
        congr 1; dsimp [α₁]; push_cast; ring
      rw [hc, lintegral_hartogs2dParamCube_radial (fun r => ENNReal.ofReal (r ^ α₁))
        (measurable_id.pow_const α₁).ennreal_ofReal]
    have he2_val : ∫⁻ x in hartogs2dParamCube,
        ENNReal.ofReal x.1 * ‖fatMonomial m n (hartogs2dParamE2 x)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (4 * Real.pi ^ 2 * (1 / (2 * (m : ℝ) + 2))) := by
      have hc : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal x.1 * ‖fatMonomial m n (hartogs2dParamE2 x)‖ₑ ^ (2 : ℝ) =
          ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal (x.1 ^ (2 * (m : ℝ) + 1)) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hr0 : 0 < x.1 := hx.1.1
        rw [← ofReal_norm, norm_fatMonomial_on_E2 hx,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num),
          ← Real.rpow_mul hr0.le, ← ENNReal.ofReal_mul hr0.le]
        congr 1
        have h1 : x.1 * x.1 ^ ((m : ℝ) * 2) = x.1 ^ (1 : ℝ) * x.1 ^ ((m : ℝ) * 2) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hr0]; congr 1; ring
      rw [hc, lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal (r ^ (2 * (m : ℝ) + 1)))
          (measurable_id.pow_const _).ennreal_ofReal,
        (lintegral_Ioo_zero_one_rpow (α := 2 * (m : ℝ) + 1)).1
          (by linarith [Nat.cast_nonneg (α := ℝ) m]),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    constructor
    · intro hge
      have hgt_int : (0 : ℤ) < 2 * ((m : ℤ) + (k : ℤ) * n) + (k : ℤ) + 2 := by
        unfold fatMinDeg at hge; omega
      have hgt_real : (0 : ℝ) < (2 * ((m : ℤ) + (k : ℤ) * n) + (k : ℤ) + 2 : ℤ) := by
        exact_mod_cast hgt_int
      have hα₁_gt : α₁ > -1 := by
        dsimp [α₁]
        push_cast at hgt_real
        linarith
      have hpos_α : 0 < α₁ + 1 := by linarith
      rw [lintegral_fatHartogsSigma hm_meas, he1_congr, he2_val,
        (lintegral_Ioo_zero_one_rpow (α := α₁)).1 hα₁_gt,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (one_div_nonneg.mpr hpos_α.le))
          (by positivity)]
      congr 1; dsimp [α₁]; ring
    · intro hlt
      have hle_int : 2 * ((m : ℤ) + (k : ℤ) * n) + (k : ℤ) + 2 ≤ 0 := by
        unfold fatMinDeg at hlt; omega
      have hle_real : ((2 * ((m : ℤ) + (k : ℤ) * n) + (k : ℤ) + 2 : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast hle_int
      have hα₁_le : α₁ ≤ -1 := by
        dsimp [α₁]
        push_cast at hle_real
        linarith
      rw [lintegral_fatHartogsSigma hm_meas, he1_congr,
        (lintegral_Ioo_zero_one_rpow (α := α₁)).2 hα₁_le,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
  have hhaus_iff : ∀ (m : ℕ) (n : ℤ),
      ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsHausdorff k) < ⊤ ↔
        ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) < ⊤ := by
    intro m n
    constructor
    · intro hh
      exact lt_of_le_of_lt (lintegral_mono' hcomm_lo le_rfl) hh
    · intro hs
      calc
        ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsHausdorff k)
            ≤ ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ)
                ∂(ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) • fatHartogsSigma k) :=
              lintegral_mono' hcomm_hi le_rfl
        _ = ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) *
              ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) :=
              lintegral_smul_measure _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs
  refine ⟨fun m n => ?_, ?_, ?_⟩
  · have hsig_iff : ∫⁻ z, ‖fatMonomial m n z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) < ⊤ ↔
        -((fatMinDeg k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n := by
      constructor
      · intro hfin
        by_contra hlt
        have hlt' := not_le.mp hlt
        rw [(hcore m n).2 hlt'] at hfin
        exact lt_irrefl ⊤ hfin
      · intro hge
        rw [(hcore m n).1 hge]
        exact ENNReal.ofReal_lt_top
    exact ⟨hsig_iff, (hhaus_iff m n).trans hsig_iff, (hcore m n).1⟩
  · have hdeg_eq : ((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) = -((fatMinDeg k : ℤ)) := by
      unfold fatMinDeg; omega
    have hge : -((fatMinDeg k : ℤ)) ≤ ((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) := by omega
    have hval := (hcore (k / 2) (-1)).1 hge
    have hpos_real : 0 < 4 * Real.pi ^ 2 *
        (1 / (2 * ((k / 2 : ℕ) : ℝ) + 2 * (k : ℝ) * ((-1 : ℤ) : ℝ) + (k : ℝ) + 2) +
          1 / (2 * ((k / 2 : ℕ) : ℝ) + 2)) := by
      have hden1_nat : 0 < 2 * (k / 2) + 2 := by omega
      have hden2_real : (0 : ℝ) < 2 * ((k / 2 : ℕ) : ℝ) + 2 * (k : ℝ) * ((-1 : ℤ) : ℝ) + (k : ℝ) + 2 := by
        have hk2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
          have hk_nat : k ≤ 2 * (k / 2) + 1 := by omega
          exact_mod_cast hk_nat
        push_cast
        linarith
      positivity
    have hfin_sig : ∫⁻ z, ‖fatMonomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) < ⊤ := by
      rw [hval]; exact ENNReal.ofReal_lt_top
    refine ⟨hdeg_eq, ?_, hfin_sig, (hhaus_iff _ _).mpr hfin_sig⟩
    rw [hval]; exact ENNReal.ofReal_pos.mpr hpos_real
  · intro hk2
    have hlt : (0 : ℤ) + (k : ℤ) * (-1) < -((fatMinDeg k : ℤ)) := by
      unfold fatMinDeg; omega
    have htop_sig := (hcore 0 (-1)).2 hlt
    refine ⟨htop_sig, ?_⟩
    rw [← top_le_iff, ← htop_sig]
    exact lintegral_mono' hcomm_lo le_rfl

/-- Pairwise angular orthogonality in `L²(dμ)` (`for both dσ_{(k)} and Euclidean dℋ³`) of distinct
Laurent modes `(m₁, n₁) ≠ (m₂, n₂)` in `ℒ_{(k)}`. -/
theorem fatHartogs_monomial_orthogonal {k m₁ m₂ : ℕ} {n₁ n₂ : ℤ} (_hk : 1 ≤ k)
    (hm₁ : -((fatMinDeg k : ℤ)) ≤ (m₁ : ℤ) + (k : ℤ) * n₁)
    (hm₂ : -((fatMinDeg k : ℤ)) ≤ (m₂ : ℤ) + (k : ℤ) * n₂)
    (hne : (m₁, n₁) ≠ (m₂, n₂)) :
    ∫ z, fatMonomial m₁ n₁ z * star (fatMonomial m₂ n₂ z) ∂(fatHartogsSigma k) = 0 ∧
    ∫ z, fatMonomial m₁ n₁ z * star (fatMonomial m₂ n₂ z) ∂(fatHartogsHausdorff k) = 0 := by
  have hpair_ne : ((m₁ : ℤ) - (m₂ : ℤ) ≠ 0) ∨ ((n₁ - n₂ : ℤ) ≠ 0) := by
    by_cases hm_eq : m₁ = m₂
    · right
      intro hn0; apply hne; ext
      · exact hm_eq
      · dsimp; omega
    · left; omega
  let F : ℂ × ℂ → ℂ := fun z => fatMonomial m₁ n₁ z * star (fatMonomial m₂ n₂ z)
  have hF_meas : Measurable F :=
    (measurable_fatMonomial m₁ n₁).mul
      ((continuous_star (R := ℂ)).measurable.comp (measurable_fatMonomial m₂ n₂))
  have hstar_exp : ∀ (q : ℤ) (θ : ℝ),
      (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I) ^ q) =
        Complex.exp ((-(q : ℂ)) * (θ : ℂ) * Complex.I) := by
    intro q θ
    rw [← Complex.exp_int_mul, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal]; ring
  have hface_zero : ∀ (param : ℝ × ℝ × ℝ → ℂ × ℂ) (w : ℝ → ℝ) (rad : ℝ → ℝ),
      Continuous param →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ rad r) →
      IntegrableOn (fun r : ℝ => w r * rad r) (Ioo (0 : ℝ) 1) →
      Measurable w → Measurable rad →
      (∀ x ∈ hartogs2dParamCube, F (param x) =
        (rad x.1 : ℂ) *
          Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
          Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I)) →
      ∫ z, F z ∂(Measure.map param
        ((volume.restrict hartogs2dParamCube).withDensity (fun x => ENNReal.ofReal (w x.1)))) = 0 := by
    intro param w rad hp_cont hw_nn hrad_nn hint_wr hw_m hrad_m hpt
    rw [integral_map hp_cont.measurable.aemeasurable hF_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (w x.1) from
          (hw_m.comp measurable_fst).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hc : ∫ x in hartogs2dParamCube, (ENNReal.ofReal (w x.1)).toReal • F (param x) =
        ∫ x in hartogs2dParamCube,
          ((w x.1 * rad x.1 : ℝ) : ℂ) *
            (Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
              Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I)) := by
      refine setIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
      rw [ENNReal.toReal_ofReal (hw_nn x.1 hx.1), Complex.real_smul, hpt x hx]
      push_cast; ring
    rw [hc]
    unfold hartogs2dParamCube
    have hprod_meas : (volume : Measure (ℝ × ℝ × ℝ)).restrict
        (Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod
          ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
            (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
    rw [hprod_meas]
    have hp1 := MeasureTheory.integral_prod_mul (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (fun θ₁ => Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I))
      (fun θ₂ => Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (θ₂ : ℂ) * Complex.I))
    have hp2 := MeasureTheory.integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := (volume.restrict (Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))
      (fun r => ((w r * rad r : ℝ) : ℂ))
      (fun p => Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (p.1 : ℂ) * Complex.I) *
        Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I))
    rw [hp2, hp1]
    rcases hpair_ne with hm_ne | hn_ne
    · have hfun :
          (fun θ₁ : ℝ => Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I)) =
          (fun θ₁ : ℝ => Complex.exp ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℂ) * (θ₁ : ℂ) * Complex.I)) := by
        ext θ₁; push_cast; rfl
      rw [hfun, integral_exp_int_mul_I_Ioo_neg_pi_pi hm_ne, zero_mul, mul_zero]
    · rw [integral_exp_int_mul_I_Ioo_neg_pi_pi hn_ne, mul_zero, mul_zero]
  set deg_sum : ℝ := ((m₁ : ℝ) + (k : ℝ) * (n₁ : ℝ)) + ((m₂ : ℝ) + (k : ℝ) * (n₂ : ℝ))
  have hdeg_gt : deg_sum + (k : ℝ) + 1 > -1 := by
    have hgt_int : (0 : ℤ) <
        ((m₁ : ℤ) + (k : ℤ) * n₁) + ((m₂ : ℤ) + (k : ℤ) * n₂) + (k : ℤ) + 2 := by
      unfold fatMinDeg at hm₁ hm₂; omega
    have hgt_real : (0 : ℝ) <
        ((((m₁ : ℤ) + (k : ℤ) * n₁) + ((m₂ : ℤ) + (k : ℤ) * n₂) + (k : ℤ) + 2 : ℤ) : ℝ) := by
      exact_mod_cast hgt_int
    dsimp [deg_sum]; push_cast at hgt_real; linarith
  have hpt_E1 : ∀ x ∈ hartogs2dParamCube, F (fatParamE1 k x) =
      ((x.1 ^ deg_sum : ℝ) : ℂ) *
        Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
        Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
    intro x hx
    have hr0 : 0 < x.1 := hx.1.1
    dsimp [F, fatMonomial, fatParamE1]
    rw [mul_pow, mul_pow, mul_zpow, mul_zpow, map_mul, map_mul, map_mul,
      map_pow, map_zpow₀, Complex.conj_ofReal, Complex.conj_ofReal,
      ← zpow_natCast (Complex.exp ((x.2.1 : ℂ) * Complex.I)) m₁,
      ← zpow_natCast (Complex.exp ((x.2.1 : ℂ) * Complex.I)) m₂,
      hstar_exp (m₂ : ℤ) x.2.1, hstar_exp n₂ x.2.2,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    have hrad_eq : ((x.1 : ℂ) ^ m₁) * ((((x.1 ^ k : ℝ) : ℂ)) ^ n₁) *
        (((x.1 : ℂ) ^ m₂) * ((((x.1 ^ k : ℝ) : ℂ)) ^ n₂)) = ((x.1 ^ deg_sum : ℝ) : ℂ) := by
      have hc1 : (x.1 : ℂ) ^ m₁ = ((x.1 ^ (m₁ : ℝ) : ℝ) : ℂ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      have hc2 : (x.1 : ℂ) ^ m₂ = ((x.1 ^ (m₂ : ℝ) : ℝ) : ℂ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      have hck1 : (((x.1 ^ k : ℝ) : ℂ)) ^ n₁ = ((x.1 ^ ((k : ℝ) * (n₁ : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_natCast x.1 k,
          ← Real.rpow_mul hr0.le]
      have hck2 : (((x.1 ^ k : ℝ) : ℂ)) ^ n₂ = ((x.1 ^ ((k : ℝ) * (n₂ : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.rpow_natCast x.1 k,
          ← Real.rpow_mul hr0.le]
      rw [hc1, hc2, hck1, hck2]
      simp only [← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    calc
      ((x.1 : ℂ) ^ m₁ * Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
          ((((x.1 ^ k : ℝ) : ℂ)) ^ n₁ * Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I)))) *
        ((x.1 : ℂ) ^ m₂ * Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I) *
          ((((x.1 ^ k : ℝ) : ℂ)) ^ n₂ * Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I)))
          = (((x.1 : ℂ) ^ m₁) * ((((x.1 ^ k : ℝ) : ℂ)) ^ n₁) *
              (((x.1 : ℂ) ^ m₂) * ((((x.1 ^ k : ℝ) : ℂ)) ^ n₂))) *
            (Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
              Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I)) *
            (Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I)) *
              Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I)) := by ring
      _ = ((x.1 ^ deg_sum : ℝ) : ℂ) *
            Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
            have he1 : Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
                Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I) =
                Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
            have he2 : Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I)) *
                Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I) =
                Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
            rw [hrad_eq, he1, he2]
  have hpt_E2 : ∀ x ∈ hartogs2dParamCube, F (hartogs2dParamE2 x) =
      ((x.1 ^ ((m₁ : ℝ) + (m₂ : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
        Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
    intro x hx
    have hr0 : 0 < x.1 := hx.1.1
    dsimp [F, fatMonomial, hartogs2dParamE2]
    rw [mul_pow, mul_pow, map_mul, map_mul, map_pow, Complex.conj_ofReal,
      ← zpow_natCast (Complex.exp ((x.2.1 : ℂ) * Complex.I)) m₁,
      ← zpow_natCast (Complex.exp ((x.2.1 : ℂ) * Complex.I)) m₂,
      hstar_exp (m₂ : ℤ) x.2.1, hstar_exp n₂ x.2.2,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    have hrad_eq : ((x.1 : ℂ) ^ m₁) * ((x.1 : ℂ) ^ m₂) =
        ((x.1 ^ ((m₁ : ℝ) + (m₂ : ℝ)) : ℝ) : ℂ) := by
      rw [Real.rpow_add hr0, Real.rpow_natCast, Real.rpow_natCast]
      push_cast; rfl
    calc
      ((x.1 : ℂ) ^ m₁ * Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
          Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I))) *
        ((x.1 : ℂ) ^ m₂ * Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I) *
          Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I))
          = (((x.1 : ℂ) ^ m₁) * ((x.1 : ℂ) ^ m₂)) *
              (Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
                Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I)) *
              (Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I)) *
                Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I)) := by ring
      _ = ((x.1 ^ ((m₁ : ℝ) + (m₂ : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) *
            Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
            have he1 : Complex.exp ((m₁ : ℤ) * ((x.2.1 : ℂ) * Complex.I)) *
                Complex.exp ((-((m₂ : ℤ) : ℂ)) * (x.2.1 : ℂ) * Complex.I) =
                Complex.exp (((m₁ : ℤ) - (m₂ : ℤ) : ℂ) * (x.2.1 : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
            have he2 : Complex.exp (n₁ * ((x.2.2 : ℂ) * Complex.I)) *
                Complex.exp ((-(n₂ : ℂ)) * (x.2.2 : ℂ) * Complex.I) =
                Complex.exp (((n₁ - n₂ : ℤ) : ℂ) * (x.2.2 : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
            rw [hrad_eq, he1, he2]
  have hint_e1_sig : IntegrableOn (fun r : ℝ => r ^ (k + 1) * r ^ deg_sum) (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_Ioo_rpow_iff zero_lt_one).mpr hdeg_gt |>.congr_fun (fun r hr => ?_)
      measurableSet_Ioo
    rw [← Real.rpow_natCast r (k + 1), ← Real.rpow_add hr.1]
    apply congrArg (r ^ ·); push_cast; ring
  have hint_e1_haus : IntegrableOn
      (fun r : ℝ => (r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1)))) * r ^ deg_sum)
      (Ioo (0 : ℝ) 1) := by
    have hcont_f1 : Continuous fun r : ℝ =>
        r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1))) := by fun_prop
    have hm_haus : Measurable fun r : ℝ =>
        (r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1)))) * r ^ deg_sum :=
      hcont_f1.measurable.mul (measurable_id.pow_const deg_sum)
    refine (hint_e1_sig.const_mul (Real.sqrt (1 + (k : ℝ) ^ 2))).mono'
      hm_haus.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hle_sq : Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1))) ≤
        Real.sqrt (1 + (k : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hp1 : r ^ (2 * (k - 1)) ≤ 1 := pow_le_one₀ hr0 hr.2.le
      nlinarith [sq_nonneg (k : ℝ)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1))) * r ^ deg_sum
          ≤ r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2) * r ^ deg_sum :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sq (pow_nonneg hr0 _))
              (Real.rpow_nonneg hr0 _)
      _ = Real.sqrt (1 + (k : ℝ) ^ 2) * (r ^ (k + 1) * r ^ deg_sum) := by ring
  have hint_e2 : IntegrableOn (fun r : ℝ => r * r ^ ((m₁ : ℝ) + (m₂ : ℝ))) (Ioo (0 : ℝ) 1) := by
    refine ((integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) m₁, Nat.cast_nonneg (α := ℝ) m₂] :
        -1 < (m₁ : ℝ) + (m₂ : ℝ) + 1)).congr_fun (fun r hr => ?_)
      measurableSet_Ioo
    have h1 : r * r ^ ((m₁ : ℝ) + (m₂ : ℝ)) = r ^ (1 : ℝ) * r ^ ((m₁ : ℝ) + (m₂ : ℝ)) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hr.1]; apply congrArg (r ^ ·); ring
  have hF_int_sig : Integrable F (fatHartogsSigma k) := by
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    calc
      ∫⁻ z, ‖F z‖ₑ ∂(fatHartogsSigma k)
          = ∫⁻ z, ‖fatMonomial m₁ n₁ z‖ₑ * ‖fatMonomial m₂ n₂ z‖ₑ ∂(fatHartogsSigma k) := by
            refine lintegral_congr fun z => ?_
            change ‖fatMonomial m₁ n₁ z * star (fatMonomial m₂ n₂ z)‖ₑ = _
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_star,
              ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ (∫⁻ z, ‖fatMonomial m₁ n₁ z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k)) ^ (1 / (2 : ℝ)) *
            (∫⁻ z, ‖fatMonomial m₂ n₂ z‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k)) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq2
            (measurable_fatMonomial m₁ n₁).eNorm.aemeasurable
            (measurable_fatMonomial m₂ n₂).eNorm.aemeasurable
      _ < ⊤ := by
          have hf1 := ((fatHartogs_laurent_lattice_iff_and_norms _hk).1 m₁ n₁).1.mpr hm₁
          have hf2 := ((fatHartogs_laurent_lattice_iff_and_norms _hk).1 m₂ n₂).1.mpr hm₂
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf1.ne)
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne)
  have hF_int_haus : Integrable F (fatHartogsHausdorff k) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    calc
      ∫⁻ z, ‖F z‖ₑ ∂(fatHartogsHausdorff k)
          ≤ ∫⁻ z, ‖F z‖ₑ ∂(ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) • fatHartogsSigma k) :=
            lintegral_mono' (fatHartogs_measure_commensurable k).2 le_rfl
      _ = ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) * ∫⁻ z, ‖F z‖ₑ ∂(fatHartogsSigma k) :=
            lintegral_smul_measure _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_int_sig.2
  have hz_e2 := hface_zero hartogs2dParamE2 (fun r => r) (fun r => r ^ ((m₁ : ℝ) + (m₂ : ℝ)))
    continuous_hartogs2dParamE2 (fun r hr => hr.1.le) (fun r hr => Real.rpow_nonneg hr.1.le _)
    hint_e2 measurable_id (measurable_id.pow_const _) hpt_E2
  constructor
  · unfold fatHartogsSigma fatSigmaBase1 hartogs2dFace2 hartogs2dBase2 at hF_int_sig ⊢
    rw [integral_add_measure (hF_int_sig.mono_measure (Measure.le_add_right le_rfl))
      (hF_int_sig.mono_measure (Measure.le_add_left le_rfl)),
      hface_zero (fatParamE1 k) (fun r => r ^ (k + 1)) (fun r => r ^ deg_sum)
        (continuous_fatParamE1 k) (fun r hr => pow_nonneg hr.1.le _)
        (fun r hr => Real.rpow_nonneg hr.1.le _) hint_e1_sig
        (measurable_id.pow_const (k + 1)) (measurable_id.pow_const deg_sum) hpt_E1,
      hz_e2, add_zero]
  · unfold fatHartogsHausdorff fatHausdorffBase1 hartogs2dFace2 hartogs2dBase2 at hF_int_haus ⊢
    rw [integral_add_measure (hF_int_haus.mono_measure (Measure.le_add_right le_rfl))
      (hF_int_haus.mono_measure (Measure.le_add_left le_rfl)),
      hface_zero (fatParamE1 k)
        (fun r => r ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * r ^ (2 * (k - 1))))
        (fun r => r ^ deg_sum) (continuous_fatParamE1 k)
        (fun r hr => mul_nonneg (pow_nonneg hr.1.le _) (Real.sqrt_nonneg _))
        (fun r hr => Real.rpow_nonneg hr.1.le _) hint_e1_haus
        ((measurable_id.pow_const (k + 1)).mul
          ((measurable_const.add ((measurable_id.pow_const _).const_mul _)).sqrt))
        (measurable_id.pow_const deg_sum) hpt_E1,
      hz_e2, add_zero]

/-! ## 4. Rank-1 Critical Mode `ψ_min^{(k)}`, Two-Sided Blow-Up, & Endpoint Theory -/

/-- Critical singular Laurent monomial `ψ_min^{(k)}(z) = z₁^{⌊k / 2⌋} z₂⁻¹` on `bℍ_{(k)}`. -/
def psiMinFat (k : ℕ) : ℂ × ℂ → ℂ :=
  fatMonomial (k / 2) (-1)

/-- Normalized `L²(μ)` critical mode `φ_min^{(k), μ}(z) = ‖ψ_min^{(k)}‖_{L²(μ)}⁻¹ · ψ_min^{(k)}(z)`. -/
def phiMinFat (μ : Measure (ℂ × ℂ)) (k : ℕ) (z : ℂ × ℂ) : ℂ :=
  (((∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂μ).toReal ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * psiMinFat k z

/-- Rank-1 orthogonal projection `P_min^{(k), μ} f(z) = ⟨f, φ_min^{(k), μ}⟩_{L²(μ)} φ_min^{(k), μ}(z)`. -/
def fatRankOnePMin (μ : Measure (ℂ × ℂ)) (k : ℕ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  (∫ w, f w * star (phiMinFat μ k w) ∂μ) * phiMinFat μ k z

/-- Smooth bounded top-face witness `1_{|z₂| = 1, 1/2 ≤ |z₁| ≤ 1} · ψ_min^{(k)}(z)` (`‖·‖ ≤ 1`). -/
def fatTopWitness (k : ℕ) (z : ℂ × ℂ) : ℂ :=
  if ‖z.2‖ = 1 ∧ (1 / 2 : ℝ) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 then psiMinFat k z else 0

/-- Radial critical Orlicz counterexample witness on `E_{1,k}` (`eq. (3.17)` / §3.2 Step 3). -/
def fatOrliczWitness (k : ℕ) (V : ℝ) (z : ℂ × ℂ) : ℂ :=
  let J : ℝ := (k : ℝ) + 2
  let D : ℝ := (fatMinDeg k : ℝ)
  let α : ℝ := ((J - D) / J + 1) / 2
  let r : ℝ := ‖z.1‖
  let u : ℝ := Real.log (1 / r)
  let v : ℝ := Real.log (1 + u)
  if ‖z.1‖ ^ k = ‖z.2‖ ∧ 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V ∧ psiMinFat k z ≠ 0 then
    (psiMinFat k z / (‖psiMinFat k z‖ : ℂ)) *
      ((r ^ (-(J - D)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-α) : ℝ) : ℂ)
  else 0

private theorem fatRankOnePMin_blowup_part {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ] {A_μ : ℝ} (_hA : 1 ≤ A_μ)
    (hlo : fatHartogsSigma k ≤ μ) (hhi : μ ≤ ENNReal.ofReal A_μ • fatHartogsSigma k) :
    (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ = 1 ∧
      (∀ f g, IsBoundedMeas f → IsBoundedMeas g →
        ∫ z, fatRankOnePMin μ k f z * star (g z) ∂μ =
          ∫ z, f z * star (fatRankOnePMin μ k g z) ∂μ) ∧
      (∀ f, IsBoundedMeas f →
        ∫⁻ z, ‖fatRankOnePMin μ k f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < fatPPlus k →
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, fatPMinus k < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤ M) ∧
    (∀ {p : ℝ}, fatPPlus k ≤ p →
      IsBoundedMeas (fatTopWitness k) ∧
        eLpNorm (fatRankOnePMin μ k (fatTopWitness k)) (ENNReal.ofReal p) μ = ⊤) ∧
    (∃ c_norm > (0 : ℝ),
      Measurable (phiMinFat μ k) ∧
      (∀ z, phiMinFat μ k z = (c_norm : ℂ) * psiMinFat k z) ∧
      (∀ z, ‖phiMinFat μ k z‖ = c_norm * ‖psiMinFat k z‖) ∧
      Integrable (phiMinFat μ k) μ) := by
  obtain ⟨⟨hp_m_gt1, hp_m_lt2⟩, hp_p_gt2, hp_m_conj, hbeta_eq⟩ := fatExponents_basic hk
  obtain ⟨_, ⟨_, hpsi_pos_sig, hpsi_fin_sig, _⟩, _⟩ := fatHartogs_laurent_lattice_iff_and_norms hk
  have hpsi_meas : Measurable (psiMinFat k) := measurable_fatMonomial (k / 2) (-1)
  have hpsi_pos : 0 < ∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂μ :=
    hpsi_pos_sig.trans_le (lintegral_mono' hlo le_rfl)
  have hpsi_fin : ∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    calc
      ∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂(ENNReal.ofReal A_μ • fatHartogsSigma k) :=
            lintegral_mono' hhi le_rfl
      _ = ENNReal.ofReal A_μ * ∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂(fatHartogsSigma k) :=
            lintegral_smul_measure _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpsi_fin_sig
  set S₂ : ℝ := (∫⁻ w, ‖psiMinFat k w‖ₑ ^ (2 : ℝ) ∂μ).toReal
  have hS₂_pos : 0 < S₂ := ENNReal.toReal_pos hpsi_pos.ne' hpsi_fin.ne
  set c_norm : ℝ := S₂ ^ (-1 / 2 : ℝ)
  have hc_pos : 0 < c_norm := Real.rpow_pos_of_pos hS₂_pos _
  have hc_sq : c_norm ^ (2 : ℝ) * S₂ = 1 := by
    dsimp [c_norm]
    rw [← Real.rpow_mul hS₂_pos.le, show (-1 / 2 : ℝ) * 2 = -1 by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hS₂_pos.ne']
  have hphi_meas : Measurable (phiMinFat μ k) := measurable_const.mul hpsi_meas
  have hphi_norm : ∀ z, ‖phiMinFat μ k z‖ = c_norm * ‖psiMinFat k z‖ := fun z => by
    unfold phiMinFat
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hphi_L2 : ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    have hc : ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (c_norm ^ (2 : ℝ)) * ∫⁻ z, ‖psiMinFat k z‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← lintegral_const_mul _ (hpsi_meas.eNorm.pow_const (2 : ℝ))]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, hphi_norm z, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _)) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.mul_rpow hc_pos.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
    rw [hc, ← ENNReal.ofReal_toReal hpsi_fin.ne, ← ENNReal.ofReal_mul (by positivity),
      hc_sq, ENNReal.ofReal_one]
  have hphi_L1 : Integrable (phiMinFat μ k) μ := by
    refine ⟨hphi_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ z, ‖phiMinFat μ k z‖ₑ ∂μ = ∫⁻ z, ‖phiMinFat μ k z‖ₑ * 1 ∂μ := by simp
      _ ≤ (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ _z, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hphi_meas.eNorm.aemeasurable aemeasurable_const
      _ < ⊤ := by
          rw [hphi_L2]; simp [ENNReal.rpow_lt_top_of_nonneg]
  have hP_map : ∀ f, IsBoundedMeas f →
      Measurable (fatRankOnePMin μ k f) ∧ Integrable (fatRankOnePMin μ k f) μ := by
    intro f _
    exact ⟨measurable_const.mul hphi_meas, hphi_L1.const_mul _⟩
  have hbm_int_pair : ∀ f, IsBoundedMeas f →
      Integrable (fun z => f z * star (phiMinFat μ k z)) μ := by
    intro f ⟨hfm, B_f, _, hBf⟩
    refine (hphi_L1.norm.const_mul B_f).mono'
      (hfm.mul ((continuous_star (R := ℂ)).measurable.comp hphi_meas)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hBf z) (norm_nonneg _)
  have hP_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ z, fatRankOnePMin μ k f z * star (g z) ∂μ =
        ∫ z, f z * star (fatRankOnePMin μ k g z) ∂μ := by
    intro f g _ _
    set cf : ℂ := ∫ w, f w * star (phiMinFat μ k w) ∂μ
    set cg : ℂ := ∫ w, g w * star (phiMinFat μ k w) ∂μ
    have hlhs : ∫ z, fatRankOnePMin μ k f z * star (g z) ∂μ = cf * star cg := by
      have h1 : (fun z => fatRankOnePMin μ k f z * star (g z)) =
          fun z => cf * star (g z * star (phiMinFat μ k z)) := by
        ext z
        dsimp only [fatRankOnePMin, cf]
        rw [star_mul, star_star, mul_assoc]
      rw [h1, MeasureTheory.integral_const_mul]
      congr 1
      simpa only [starL'_apply] using
        (starL' ℝ (A := ℂ)).integral_comp_comm (fun w => g w * star (phiMinFat μ k w))
    have hrhs : ∫ z, f z * star (fatRankOnePMin μ k g z) ∂μ = cf * star cg := by
      have h1 : (fun z => f z * star (fatRankOnePMin μ k g z)) =
          fun z => (star cg) * (f z * star (phiMinFat μ k z)) := by
        ext z
        dsimp only [fatRankOnePMin, cg]
        rw [star_mul]
        ring
      rw [h1, MeasureTheory.integral_const_mul, mul_comm]
    rw [hlhs, hrhs]
  have hP_L2 : ∀ f, IsBoundedMeas f →
      ∫⁻ z, ‖fatRankOnePMin μ k f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
    intro f hf
    unfold fatRankOnePMin
    set cf : ℂ := ∫ w, f w * star (phiMinFat μ k w) ∂μ
    have hc : ∫⁻ z, ‖cf * phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ =
        (‖cf‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← lintegral_const_mul _ (hphi_meas.eNorm.pow_const (2 : ℝ))]
      refine lintegral_congr fun z => ?_
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [hc, hphi_L2, mul_one]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hcs : ‖cf‖ₑ ≤ (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      calc
        ‖cf‖ₑ ≤ ∫⁻ w, ‖f w * star (phiMinFat μ k w)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ w, ‖f w‖ₑ * ‖phiMinFat μ k w‖ₑ ∂μ := by
              refine lintegral_congr fun w => ?_
              rw [← ofReal_norm, norm_mul, norm_star, ENNReal.ofReal_mul (norm_nonneg _),
                ofReal_norm, ofReal_norm]
        _ ≤ (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
              (∫⁻ w, ‖phiMinFat μ k w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hf.1.eNorm.aemeasurable
                hphi_meas.eNorm.aemeasurable
        _ = (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by rw [hphi_L2]; simp
    calc
      ‖cf‖ₑ ^ (2 : ℝ) ≤ ((∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hcs (by norm_num)
      _ = ∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← ENNReal.rpow_mul]; norm_num
  have heLp_phi_mul : ∀ (c : ℂ) {q : ℝ}, 0 < q →
      eLpNorm (fun z => c * phiMinFat μ k z) (ENNReal.ofReal q) μ =
        ‖c‖ₑ * (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ q ∂μ) ^ (1 / q) := by
    intro c q hq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      (show Measurable fun z => c * phiMinFat μ k z from
        measurable_const.mul hphi_meas).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    have hc : ∫⁻ z, ‖c * phiMinFat μ k z‖ₑ ^ q ∂μ =
        ‖c‖ₑ ^ q * ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ q ∂μ := by
      rw [← lintegral_const_mul _ (hphi_meas.eNorm.pow_const q)]
      refine lintegral_congr fun z => ?_
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [hc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  -- Top-face witness properties
  have htop_le1 : ∀ z, ‖fatTopWitness k z‖ ≤ 1 := by
    intro z
    unfold fatTopWitness
    split_ifs with hz
    · unfold psiMinFat fatMonomial
      rw [norm_mul, norm_pow, norm_zpow, hz.1, one_zpow, mul_one]
      exact pow_le_one₀ (norm_nonneg _) hz.2.2
    · simp
  have htop_bm : IsBoundedMeas (fatTopWitness k) := by
    have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
    have hS : MeasurableSet {z : ℂ × ℂ | ‖z.2‖ = 1 ∧ (1 / 2 : ℝ) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1} :=
      (measurableSet_eq_fun hsnd.norm measurable_const).inter
        ((measurableSet_le measurable_const hfst.norm).inter
          (measurableSet_le hfst.norm measurable_const))
    refine ⟨?_, 1, zero_le_one, htop_le1⟩
    unfold fatTopWitness
    exact Measurable.ite hS hpsi_meas measurable_const
  have htop_inner_ge : c_norm * (3 * Real.pi ^ 2 / 2 * (1 / 2 : ℝ) ^ k) ≤
      ‖∫ w, fatTopWitness k w * star (phiMinFat μ k w) ∂μ‖ := by
    let gr : ℂ × ℂ → ℝ := fun w =>
      if ‖w.2‖ = 1 ∧ (1 / 2 : ℝ) ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ 1 then c_norm * ‖psiMinFat k w‖ ^ 2 else 0
    have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
    have hS : MeasurableSet {w : ℂ × ℂ | ‖w.2‖ = 1 ∧ (1 / 2 : ℝ) ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ 1} :=
      (measurableSet_eq_fun hsnd.norm measurable_const).inter
        ((measurableSet_le measurable_const hfst.norm).inter
          (measurableSet_le hfst.norm measurable_const))
    have hgr_m : Measurable gr := Measurable.ite hS
      ((hpsi_meas.norm.pow_const 2).const_mul c_norm) measurable_const
    have hgr_nn : ∀ w, 0 ≤ gr w := fun w => by
      dsimp [gr]; split_ifs
      · positivity
      · exact le_rfl
    have hgr_int : Integrable gr μ := by
      refine (integrable_const c_norm).mono' hgr_m.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (hgr_nn w)]
      dsimp [gr]; split_ifs with hw
      · have hle1 : ‖psiMinFat k w‖ ≤ 1 := by
          unfold psiMinFat fatMonomial
          rw [norm_mul, norm_pow, norm_zpow, hw.1, one_zpow, mul_one]
          exact pow_le_one₀ (norm_nonneg _) hw.2.2
        have hsq1 : ‖psiMinFat k w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hle1
        nlinarith
      · exact hc_pos.le
    have hpt : ∀ w, fatTopWitness k w * star (phiMinFat μ k w) = (gr w : ℂ) := by
      intro w
      unfold fatTopWitness phiMinFat
      dsimp [gr]
      split_ifs with hw
      · rw [map_mul, Complex.conj_ofReal]
        calc
          psiMinFat k w * ((c_norm : ℂ) * star (psiMinFat k w))
              = (c_norm : ℂ) * (psiMinFat k w * star (psiMinFat k w)) := by ring
          _ = ((c_norm * ‖psiMinFat k w‖ ^ 2 : ℝ) : ℂ) := by
                rw [show star (psiMinFat k w) = (starRingEnd ℂ) (psiMinFat k w) from rfl,
                  Complex.mul_conj, Complex.normSq_eq_norm_sq]
                push_cast; ring
      · simp
    have hl_ge : ENNReal.ofReal (c_norm * (3 * Real.pi ^ 2 / 2 * (1 / 2 : ℝ) ^ k)) ≤
        ∫⁻ w, ENNReal.ofReal (gr w) ∂μ := by
      refine le_trans ?_ (lintegral_mono' hlo le_rfl)
      rw [lintegral_fatHartogsSigma hgr_m.ennreal_ofReal]
      refine le_trans ?_ le_add_self
      have hsub : ∫⁻ x in hartogs2dParamCube,
          (Ioo (1 / 2 : ℝ) 1).indicator
            (fun r => ENNReal.ofReal (c_norm * (1 / 2 : ℝ) ^ k * r)) x.1 ≤
          ∫⁻ x in hartogs2dParamCube, ENNReal.ofReal x.1 * ENNReal.ofReal (gr (hartogs2dParamE2 x)) := by
        refine setLIntegral_mono' measurableSet_hartogs2dParamCube fun x hx => ?_
        by_cases hrx : x.1 ∈ Ioo (1 / 2 : ℝ) 1
        · rw [indicator_of_mem hrx]
          have hn1 : ‖(hartogs2dParamE2 x).1‖ = x.1 := by
            dsimp [hartogs2dParamE2]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
              norm_exp_ofReal_mul_I, mul_one]
          have hn2 : ‖(hartogs2dParamE2 x).2‖ = 1 := norm_exp_ofReal_mul_I _
          have hcond : ‖(hartogs2dParamE2 x).2‖ = 1 ∧
              (1 / 2 : ℝ) ≤ ‖(hartogs2dParamE2 x).1‖ ∧ ‖(hartogs2dParamE2 x).1‖ ≤ 1 := by
            rw [hn1, hn2]; exact ⟨rfl, hrx.1.le, hrx.2.le⟩
          dsimp [gr]; rw [if_pos hcond, ← ENNReal.ofReal_mul hx.1.1.le]
          apply ENNReal.ofReal_le_ofReal
          unfold psiMinFat
          rw [norm_fatMonomial_on_E2 hx, Real.rpow_natCast]
          have h2k : (1 / 2 : ℝ) ^ k ≤ (x.1 ^ (k / 2)) ^ 2 := by
            rw [← pow_mul]
            have hle_exp : (k / 2) * 2 ≤ k := Nat.div_mul_le_self k 2
            calc
              (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ ((k / 2) * 2) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
              _ ≤ x.1 ^ ((k / 2) * 2) := pow_le_pow_left₀ (by norm_num) hrx.1.le _
          calc
            c_norm * (1 / 2 : ℝ) ^ k * x.1
                = x.1 * (c_norm * (1 / 2 : ℝ) ^ k) := by ring
            _ ≤ x.1 * (c_norm * (x.1 ^ (k / 2)) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2k hc_pos.le) hx.1.1.le
        · rw [indicator_of_notMem hrx]; exact zero_le
      refine le_trans ?_ hsub
      rw [lintegral_hartogs2dParamCube_radial
          (fun r => (Ioo (1 / 2 : ℝ) 1).indicator
            (fun s => ENNReal.ofReal (c_norm * (1 / 2 : ℝ) ^ k * s)) r)
          (((measurable_id.const_mul _).ennreal_ofReal).indicator measurableSet_Ioo),
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, max_eq_left (by norm_num), min_eq_left le_rfl,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint_lin : IntervalIntegrable (fun s : ℝ => c_norm * (1 / 2 : ℝ) ^ k * s) volume (1 / 2) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hnn_lin : 0 ≤ᵐ[volume.restrict (Ioc (1 / 2 : ℝ) 1)]
          fun s : ℝ => c_norm * (1 / 2 : ℝ) ^ k * s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have : (0 : ℝ) < s := by linarith [hs.1]
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lin.1 hnn_lin,
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_id]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq; congr 1; norm_num; ring
    simp_rw [hpt]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hgr_nn)]
    have hl_eq := (ofReal_integral_eq_lintegral_ofReal hgr_int
      (Filter.Eventually.of_forall hgr_nn)).symm
    rw [hl_eq] at hl_ge
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgr_nn)).mp hl_ge
  -- Lower bound & divergence of `∫⁻ z, ‖phiMinFat μ k z‖ₑ^q ∂μ` on `E_{1, k}`
  have hphi_moment_E1 :
      (∀ {q : ℝ}, 2 ≤ q → q < fatPPlus k →
        ENNReal.ofReal (4 * Real.pi ^ 2 * c_norm ^ q /
            ((fatMinDeg k : ℝ) * (fatPPlus k - q))) ≤
          ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ q ∂μ) ∧
      (∀ {q : ℝ}, fatPPlus k ≤ q → ∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ q ∂μ = ⊤) := by
    have hdeg_min : ((k / 2 : ℕ) : ℝ) + (k : ℝ) * ((-1 : ℤ) : ℝ) = -(fatMinDeg k : ℝ) := by
      have hi : ((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) = -((fatMinDeg k : ℤ)) := by
        unfold fatMinDeg; omega
      have hr : ((((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) : ℤ) : ℝ) =
          ((-((fatMinDeg k : ℤ)) : ℤ) : ℝ) := congrArg Int.cast hi
      push_cast at hr; exact hr
    have he1_id : ∀ {q : ℝ}, 0 < q →
        ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ (k + 1)) * ‖phiMinFat μ k (fatParamE1 k x)‖ₑ ^ q =
        ENNReal.ofReal (4 * Real.pi ^ 2 * c_norm ^ q) *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q)) := by
      intro q hq0
      have hc : ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal (x.1 ^ (k + 1)) * ‖phiMinFat μ k (fatParamE1 k x)‖ₑ ^ q =
          ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal (c_norm ^ q) *
              ENNReal.ofReal (x.1 ^ ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q)) := by
        refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
        have hr0 : 0 < x.1 := hx.1.1
        unfold psiMinFat at hphi_norm
        rw [← ofReal_norm, hphi_norm, norm_fatMonomial_on_E1 hx, hdeg_min,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hr0.le _)) hq0.le,
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_natCast x.1 (k + 1),
          show x.1 ^ ((k + 1 : ℕ) : ℝ) * (c_norm ^ q * x.1 ^ (-(fatMinDeg k : ℝ) * q)) =
            c_norm ^ q * (x.1 ^ ((k + 1 : ℕ) : ℝ) * x.1 ^ (-(fatMinDeg k : ℝ) * q)) by ring,
          ← Real.rpow_add hr0]
        congr 2; push_cast; ring
      rw [hc,
        lintegral_hartogs2dParamCube_radial
          (fun r => ENNReal.ofReal (c_norm ^ q) *
            ENNReal.ofReal (r ^ ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q)))
          (((measurable_id.pow_const _).ennreal_ofReal).const_mul _),
        lintegral_const_mul _
          (show Measurable fun r : ℝ => ENNReal.ofReal (r ^ ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q))
            from (measurable_id.pow_const _).ennreal_ofReal),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hm_pos : (0 : ℝ) < (fatMinDeg k : ℝ) := Nat.cast_pos.mpr (fatMinDeg_pos hk)
    constructor
    · intro q hq2 hqp
      have hq0 : 0 < q := by linarith
      have hexp_eq : ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q) + 1 =
          (fatMinDeg k : ℝ) * (fatPPlus k - q) := by
        unfold fatPPlus; field_simp [hm_pos.ne']; ring
      have hexp_gt : (k : ℝ) + 1 - (fatMinDeg k : ℝ) * q > -1 := by
        have hpos : 0 < (fatMinDeg k : ℝ) * (fatPPlus k - q) := mul_pos hm_pos (by linarith)
        linarith
      refine le_trans ?_ (lintegral_mono' hlo le_rfl)
      rw [lintegral_fatHartogsSigma (hphi_meas.eNorm.pow_const q)]
      refine le_trans ?_ le_self_add
      rw [he1_id hq0, (lintegral_Ioo_zero_one_rpow (α := _)).1 hexp_gt, hexp_eq,
        ← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq; congr 1; ring
    · intro q hqp
      have hq0 : 0 < q := by linarith
      have hexp_eq : ((k : ℝ) + 1 - (fatMinDeg k : ℝ) * q) + 1 =
          (fatMinDeg k : ℝ) * (fatPPlus k - q) := by
        unfold fatPPlus; field_simp [hm_pos.ne']; ring
      have hexp_le : (k : ℝ) + 1 - (fatMinDeg k : ℝ) * q ≤ -1 := by
        have hnp : (fatMinDeg k : ℝ) * (fatPPlus k - q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith)
        linarith
      rw [← top_le_iff]
      refine le_trans ?_ (lintegral_mono' hlo le_rfl)
      rw [lintegral_fatHartogsSigma (hphi_meas.eNorm.pow_const q), he1_id hq0,
        (lintegral_Ioo_zero_one_rpow (α := _)).2 hexp_le,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
  -- Clause (2): Upper blow-up across `2 ≤ p < fatPPlus k`
  set m_univ : ℝ := max 1 (μ Set.univ).toReal
  have hmuniv_pos : 0 < m_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_pos : (0 : ℝ) < (fatMinDeg k : ℝ) := Nat.cast_pos.mpr (fatMinDeg_pos hk)
  set C_in : ℝ := c_norm * (3 * Real.pi ^ 2 / 2 * (1 / 2 : ℝ) ^ k)
  have hCin_pos : 0 < C_in := by dsimp [C_in]; positivity
  set B_rad : ℝ := min 1 (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ))
  have hBrad_pos : 0 < B_rad := lt_min zero_lt_one (by positivity)
  set c_plus : ℝ := (C_in * c_norm / m_univ) * B_rad ^ (1 / (2 : ℝ)) *
      (1 / fatPPlus k) ^ (1 / (2 : ℝ))
  have hc_plus_pos : 0 < c_plus := by dsimp [c_plus]; positivity
  have hUpperBlowup : ∀ {p : ℝ}, 2 ≤ p → p < fatPPlus k →
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ := by
    intro p hp2 hpp
    have hp0 : 0 < p := by linarith
    refine ⟨fatTopWitness k, htop_bm, ?_, ?_⟩
    · by_contra h0
      have hez : eLpNorm (fatTopWitness k) (ENNReal.ofReal p) μ = 0 :=
        le_antisymm (not_lt.mp h0) zero_le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top htop_bm.1.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le] at hez
      have hlz : ∫⁻ z, ‖fatTopWitness k z‖ₑ ^ p ∂μ = 0 :=
        ((ENNReal.rpow_eq_zero_iff.mp hez).resolve_right
          (fun h => not_lt_of_gt (one_div_pos.mpr hp0) h.2)).1
      have hae_pow : (fun z => ‖fatTopWitness k z‖ₑ ^ p) =ᵐ[μ] 0 :=
        (lintegral_eq_zero_iff (htop_bm.1.eNorm.pow_const p)).mp hlz
      have hint0 : ∫ w, fatTopWitness k w * star (phiMinFat μ k w) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae_pow] with w hw
        change ‖fatTopWitness k w‖ₑ ^ p = 0 at hw
        have hnw : ‖fatTopWitness k w‖ₑ = 0 :=
          ((ENNReal.rpow_eq_zero_iff.mp hw).resolve_right (fun h => not_lt_of_gt hp0 h.2)).1
        rw [eNorm_eq_zero.mp hnw, zero_mul, Pi.zero_apply]
      rw [hint0, norm_zero] at htop_inner_ge
      linarith
    · have hf_le : eLpNorm (fatTopWitness k) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal m_univ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          htop_bm.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        have hl_le : ∫⁻ z, ‖fatTopWitness k z‖ₑ ^ p ∂μ ≤ ENNReal.ofReal m_univ := by
          calc
            ∫⁻ z, ‖fatTopWitness k z‖ₑ ^ p ∂μ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂μ := by
              refine lintegral_mono fun z => ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (norm_nonneg _) (htop_le1 z) hp0.le)
            _ = μ Set.univ := by simp
            _ = ENNReal.ofReal (μ Set.univ).toReal := (ENNReal.ofReal_toReal (measure_lt_top μ _).ne).symm
            _ ≤ ENNReal.ofReal m_univ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
        calc
          (∫⁻ z, ‖fatTopWitness k z‖ₑ ^ p ∂μ) ^ (1 / p)
              ≤ (ENNReal.ofReal m_univ) ^ (1 / p) := ENNReal.rpow_le_rpow hl_le (by positivity)
          _ = ENNReal.ofReal (m_univ ^ (1 / p)) := ENNReal.ofReal_rpow_of_pos hmuniv_pos
          _ ≤ ENNReal.ofReal m_univ := by
                apply ENNReal.ofReal_le_ofReal
                calc
                  m_univ ^ (1 / p) ≤ m_univ ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
                      (div_le_one hp0 |>.mpr (by linarith))
                  _ = m_univ := Real.rpow_one _
      unfold fatRankOnePMin
      rw [heLp_phi_mul _ hp0]
      have hmom := hphi_moment_E1.1 hp2 hpp
      have hinv_pplus : -1 / fatPPlus k = -(fatMinDeg k : ℝ) / ((k : ℝ) + 2) := by
        unfold fatPPlus; field_simp [hm_pos.ne']
      have hδ_pos : 0 < fatPPlus k - p := by linarith
      have hroot_ge : (1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
          (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤
          (1 / (fatPPlus k - p)) ^ (1 / p) := by
        rw [← hinv_pplus]
        by_cases hδ1 : fatPPlus k - p ≤ 1
        · have h1_le : (1 / fatPPlus k) ^ (1 / (2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one (by positivity) (div_le_one (by linarith) |>.mpr (by linarith)) (by norm_num)
          have hexp_ge : -(1 / p) ≤ -1 / fatPPlus k := by
            have h1 : 1 / fatPPlus k ≤ 1 / p := one_div_le_one_div_of_le hp0 hpp.le
            rw [neg_div]; linarith
          have hrp : (fatPPlus k - p) ^ (-1 / fatPPlus k) ≤ (fatPPlus k - p) ^ (-(1 / p)) :=
            Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1 hexp_ge
          rw [one_div (fatPPlus k - p), Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
          calc
            (1 / fatPPlus k) ^ (1 / (2 : ℝ)) * (fatPPlus k - p) ^ (-1 / fatPPlus k)
                ≤ 1 * (fatPPlus k - p) ^ (-(1 / p)) :=
                  mul_le_mul h1_le hrp (by positivity) zero_le_one
            _ = (fatPPlus k - p) ^ (-(1 / p)) := one_mul _
        · have hδ1' := not_le.mp hδ1
          have hδ_lt_pp : fatPPlus k - p ≤ fatPPlus k := by linarith
          have h1 : (1 / fatPPlus k) ^ (1 / (2 : ℝ)) ≤ (1 / (fatPPlus k - p)) ^ (1 / p) := by
            calc
              (1 / fatPPlus k) ^ (1 / (2 : ℝ)) ≤ (1 / fatPPlus k) ^ (1 / p) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity)
                  (div_le_one (by linarith) |>.mpr (by linarith))
                  (one_div_le_one_div_of_le (by norm_num) hp2)
              _ ≤ (1 / (fatPPlus k - p)) ^ (1 / p) :=
                Real.rpow_le_rpow (by positivity)
                  (one_div_le_one_div_of_le hδ_pos hδ_lt_pp) (by positivity)
          have h2 : (fatPPlus k - p) ^ (-1 / fatPPlus k) ≤ 1 := by
            rw [show -1 / fatPPlus k = -(1 / fatPPlus k) by ring, Real.rpow_neg hδ_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hδ1'.le (by positivity))
          calc
            (1 / fatPPlus k) ^ (1 / (2 : ℝ)) * (fatPPlus k - p) ^ (-1 / fatPPlus k)
                ≤ (1 / (fatPPlus k - p)) ^ (1 / p) * 1 :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (1 / (fatPPlus k - p)) ^ (1 / p) := mul_one _
      have hB_root : B_rad ^ (1 / (2 : ℝ)) ≤ (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ)) ^ (1 / p) := by
        calc
          B_rad ^ (1 / (2 : ℝ)) ≤ B_rad ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_ge hBrad_pos (min_le_left _ _)
              (one_div_le_one_div_of_le (by norm_num) hp2)
          _ ≤ (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ)) ^ (1 / p) :=
            Real.rpow_le_rpow hBrad_pos.le (min_le_right _ _) (by positivity)
      have hphi_ge : ENNReal.ofReal (c_norm * B_rad ^ (1 / (2 : ℝ)) *
          (1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
          (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) ≤
          (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ p ∂μ) ^ (1 / p) := by
        calc
          ENNReal.ofReal (c_norm * B_rad ^ (1 / (2 : ℝ)) *
              (1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
              (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)))
              ≤ ENNReal.ofReal
                  ((4 * Real.pi ^ 2 * c_norm ^ p / ((fatMinDeg k : ℝ) * (fatPPlus k - p))) ^ (1 / p)) := by
                apply ENNReal.ofReal_le_ofReal
                have hsplit : (4 * Real.pi ^ 2 * c_norm ^ p /
                    ((fatMinDeg k : ℝ) * (fatPPlus k - p))) ^ (1 / p) =
                    c_norm * (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ)) ^ (1 / p) *
                      (1 / (fatPPlus k - p)) ^ (1 / p) := by
                  have hrew : 4 * Real.pi ^ 2 * c_norm ^ p /
                      ((fatMinDeg k : ℝ) * (fatPPlus k - p)) =
                      c_norm ^ p * (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ)) *
                        (1 / (fatPPlus k - p)) := by
                    field_simp [hm_pos.ne', hδ_pos.ne']
                  rw [hrew, Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
                rw [hsplit]
                calc
                  c_norm * B_rad ^ (1 / (2 : ℝ)) * (1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
                      (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))
                      = c_norm * B_rad ^ (1 / (2 : ℝ)) *
                          ((1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
                            (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) := by ring
                  _ ≤ c_norm * (4 * Real.pi ^ 2 / (fatMinDeg k : ℝ)) ^ (1 / p) *
                        (1 / (fatPPlus k - p)) ^ (1 / p) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hB_root hc_pos.le) hroot_ge
                          (by positivity) (by positivity)
          _ = (ENNReal.ofReal (4 * Real.pi ^ 2 * c_norm ^ p /
                ((fatMinDeg k : ℝ) * (fatPPlus k - p)))) ^ (1 / p) :=
              (ENNReal.ofReal_rpow_of_pos (by positivity)).symm
          _ ≤ (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ p ∂μ) ^ (1 / p) :=
              ENNReal.rpow_le_rpow hmom (by positivity)
      have hin_ge : ENNReal.ofReal C_in ≤ ‖∫ w, fatTopWitness k w * star (phiMinFat μ k w) ∂μ‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal htop_inner_ge
      calc
        ENNReal.ofReal (c_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
            eLpNorm (fatTopWitness k) (ENNReal.ofReal p) μ
            ≤ ENNReal.ofReal (c_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
                ENNReal.ofReal m_univ := mul_le_mul_of_nonneg_left hf_le zero_le
        _ = ENNReal.ofReal C_in *
              ENNReal.ofReal (c_norm * B_rad ^ (1 / (2 : ℝ)) *
                (1 / fatPPlus k) ^ (1 / (2 : ℝ)) *
                (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCin_pos.le]
              congr 1; dsimp [c_plus]; field_simp [hmuniv_pos.ne']
        _ ≤ ‖∫ w, fatTopWitness k w * star (phiMinFat μ k w) ∂μ‖ₑ *
              (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ p ∂μ) ^ (1 / p) := mul_le_mul' hin_ge hphi_ge
  -- Clause (3): Lower blow-up across `fatPMinus k < p ≤ 2` via `selfAdjoint_lp_duality_iff`
  set scale_lo : ℝ := fatPPlus k / (fatPMinus k - 1)
  have hscale_lo_pos : 0 < scale_lo := by dsimp [scale_lo]; exact div_pos (by linarith) (by linarith)
  set c_minus : ℝ := c_plus * scale_lo ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))
  have hc_minus_pos : 0 < c_minus := by dsimp [c_minus]; positivity
  have hLowerBlowup : ∀ {p M : ℝ}, fatPMinus k < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤ M := by
    intro p M hp_lo hp_hi hM hbound
    have hpm1 : 0 < p - 1 := by linarith
    have hp_gt1 : 1 < p := by linarith
    have hdual := (selfAdjoint_lp_duality_iff μ (fatRankOnePMin μ k) hP_map hP_symm hp_gt1 hM).mp hbound
    set p' : ℝ := p / (p - 1)
    have hp'_ge2 : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hp'_lt : p' < fatPPlus k := by
      dsimp [p']
      rw [div_lt_iff₀ hpm1]
      have h1 : (fatPPlus k - 1) * fatPMinus k = fatPPlus k := by
        rw [hp_m_conj]; field_simp [(show fatPPlus k - 1 ≠ 0 by linarith)]
      nlinarith
    obtain ⟨f, hf_bm, hf_pos, hf_low⟩ := hUpperBlowup hp'_ge2 hp'_lt
    have hf_fin : eLpNorm f (ENNReal.ofReal p') μ < ⊤ := hf_bm.eLpNorm_lt_top μ (by linarith)
    have hcomb := hf_low.trans (hdual f hf_bm)
    have hM_ge_p' : c_plus * (fatPPlus k - p') ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤ M := by
      have h1 := (ENNReal.mul_le_mul_iff_left hf_pos.ne' hf_fin.ne).mp hcomb
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1
    refine le_trans ?_ hM_ge_p'
    have hgap_le : fatPPlus k - p' ≤ scale_lo * (p - fatPMinus k) := by
      have hid : fatPPlus k - p' = (fatPPlus k - 1) * (p - fatPMinus k) / (p - 1) := by
        dsimp [p']; rw [hp_m_conj]
        field_simp [hpm1.ne', (show fatPPlus k - 1 ≠ 0 by linarith)]; ring
      rw [hid, div_le_iff₀ hpm1]
      have hsub_le : fatPMinus k - 1 ≤ p - 1 := by linarith
      have h1 : (fatPPlus k - 1) ≤ scale_lo * (fatPMinus k - 1) := by
        dsimp [scale_lo]
        rw [div_mul_cancel₀ _ (by linarith)]
        linarith
      calc
        (fatPPlus k - 1) * (p - fatPMinus k)
            ≤ (scale_lo * (fatPMinus k - 1)) * (p - fatPMinus k) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ (scale_lo * (p - 1)) * (p - fatPMinus k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsub_le hscale_lo_pos.le) (by linarith)
        _ = scale_lo * (p - fatPMinus k) * (p - 1) := by ring
    have hrp : (scale_lo * (p - fatPMinus k)) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤
        (fatPPlus k - p') ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) := by
      have hexp_neg : -(fatMinDeg k : ℝ) / ((k : ℝ) + 2) =
          -((fatMinDeg k : ℝ) / ((k : ℝ) + 2)) := by ring
      rw [hexp_neg, Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hgap_le (by positivity))
    rw [Real.mul_rpow hscale_lo_pos.le (by linarith)] at hrp
    dsimp [c_minus]
    calc
      c_plus * scale_lo ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) *
          (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))
          = c_plus * (scale_lo ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) *
              (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) := by ring
      _ ≤ c_plus * (fatPPlus k - p') ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hrp hc_plus_pos.le
  -- Clause (4): Divergence (`= ⊤`) for all `p ≥ fatPPlus k`
  have hDivAbove : ∀ {p : ℝ}, fatPPlus k ≤ p →
      IsBoundedMeas (fatTopWitness k) ∧
        eLpNorm (fatRankOnePMin μ k (fatTopWitness k)) (ENNReal.ofReal p) μ = ⊤ := by
    intro p hpp
    have hp0 : 0 < p := by linarith
    refine ⟨htop_bm, ?_⟩
    unfold fatRankOnePMin
    rw [heLp_phi_mul _ hp0, hphi_moment_E1.2 hpp,
      ENNReal.top_rpow_of_pos (by positivity)]
    have hne0 : ‖∫ w, fatTopWitness k w * star (phiMinFat μ k w) ∂μ‖ₑ ≠ 0 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_pos.mpr (hCin_pos.trans_le htop_inner_ge)).ne'
    exact ENNReal.mul_top hne0
  exact ⟨⟨hphi_L2, hP_symm, hP_L2⟩, ⟨c_plus, hc_plus_pos, hUpperBlowup⟩,
    ⟨c_minus, hc_minus_pos, hLowerBlowup⟩, hDivAbove,
    ⟨c_norm, hc_pos, hphi_meas, fun _ => rfl, hphi_norm, hphi_L1⟩⟩

private theorem fatRankOnePMin_orlicz_part {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ] {A_μ : ℝ} (hA : 1 ≤ A_μ)
    (hlo : fatHartogsSigma k ≤ μ) (hhi : μ ≤ ENNReal.ofReal A_μ • fatHartogsSigma k)
    {c_norm : ℝ} (hc_pos : 0 < c_norm)
    (hphi_meas : Measurable (phiMinFat μ k))
    (hphi_def : ∀ z, phiMinFat μ k z = (c_norm : ℂ) * psiMinFat k z)
    (hphi_norm : ∀ z, ‖phiMinFat μ k z‖ = c_norm * ‖psiMinFat k z‖)
    (hphi_L1 : Integrable (phiMinFat μ k) μ) :
    (∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ fatBetaCrit k →
      IsBoundedMeas (fatOrliczWitness k V) ∧
      (∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
          (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl) ∧
    (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M < ENNReal.ofReal t * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖} ∧
        ENNReal.ofReal M <
          ENNReal.ofReal (t ^ fatPMinus k) * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖}) ∧
      ENNReal.ofReal M < eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) 1 μ ∧
      ENNReal.ofReal M <
        eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) (ENNReal.ofReal (fatPMinus k)) μ) ∧
    (∀ {p M : ℝ}, 1 ≤ p → p ≤ fatPMinus k → 0 ≤ M →
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
          eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ) := by
  obtain ⟨⟨hp_m_gt1, _⟩, _, _, _⟩ := fatExponents_basic hk
  have hm_pos : (0 : ℝ) < (fatMinDeg k : ℝ) := Nat.cast_pos.mpr (fatMinDeg_pos hk)
  have hpsi_meas : Measurable (psiMinFat k) := measurable_fatMonomial (k / 2) (-1)
  have hA_pos : 0 < A_μ := zero_lt_one.trans_le hA
  set m_univ : ℝ := max 1 (μ Set.univ).toReal
  have hmuniv_pos : 0 < m_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Clause (5): Critical Orlicz counterexample `fatOrliczWitness k V`, weak-`(p_-, p_-)` failure,
  -- and `L^p(μ)` unboundedness for ALL `1 ≤ p ≤ fatPMinus k`
  set J : ℝ := (k : ℝ) + 2
  set D : ℝ := (fatMinDeg k : ℝ)
  set α : ℝ := ((J - D) / J + 1) / 2
  have hDJ : D < J := by
    dsimp [D, J]; have := @fatMinDeg_le k; exact_mod_cast (by omega : fatMinDeg k < k + 2)
  have hJD : 0 < J - D := by linarith
  have hJ : 0 < J := by dsimp [J]; positivity
  have hα_lo : (J - D) / J < α := by
    dsimp [α]; have : (J - D) / J < 1 := div_lt_one hJ |>.mpr (by linarith); linarith
  have hα_hi : α < 1 := by
    dsimp [α]; have : (J - D) / J < 1 := div_lt_one hJ |>.mpr (by linarith); linarith
  have hpm_JD : J / (J - D) = fatPMinus k := rfl
  have hbeta_JD : D / (J - D) = fatBetaCrit k := rfl
  have hαpm_gt1 : 1 < α * fatPMinus k := by
    rw [← hpm_JD]
    have h1 : (J - D) / J * (J / (J - D)) = 1 := by field_simp [hJ.ne', hJD.ne']
    rw [← h1]
    exact mul_lt_mul_of_pos_right hα_lo (div_pos hJ hJD)
  set C_orl : ℝ := A_μ * (4 * Real.pi ^ 2) *
      ((1 + (J - D)) ^ (D / (J - D)) / (α * fatPMinus k - 1)) + 1
  have hCorl_pos : 0 < C_orl := by
    have hden_pos : 0 < α * fatPMinus k - 1 := sub_pos.mpr hαpm_gt1
    dsimp [C_orl]; positivity
  have horl_props : ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ fatBetaCrit k →
      IsBoundedMeas (fatOrliczWitness k V) ∧
      (∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
          (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl ∧
      4 * Real.pi ^ 2 * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, fatOrliczWitness k V z * star (phiMinFat μ k z) ∂μ‖ := by
    intro V β hV hβ0 hβ_hi
    have hV0 : 0 < V := zero_lt_one.trans hV
    rw [← hbeta_JD] at hβ_hi
    obtain ⟨⟨B_g, hBg0, hg_B⟩, hpair_g, hmod_g⟩ :=
      general_radial_orlicz_counterexample hm_pos hDJ hα_lo hα_hi hV0 hβ0 hβ_hi
    let g_V : ℝ → ℝ := fun r =>
      let u := Real.log (1 / r)
      let v := Real.log (1 + u)
      if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
        r ^ (-(J - D)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-α)
      else 0
    have hgV_meas : Measurable g_V := by
      let u_fn : ℝ → ℝ := fun r => Real.log (1 / r)
      let v_fn : ℝ → ℝ := fun r => Real.log (1 + u_fn r)
      have hu : Measurable u_fn := Real.measurable_log.comp (measurable_const.div measurable_id)
      have hv : Measurable v_fn := Real.measurable_log.comp (measurable_const.add hu)
      have hS1 : MeasurableSet {r : ℝ | (0 : ℝ) < r} := measurableSet_lt measurable_const measurable_id
      have hS2 : MeasurableSet {r : ℝ | r < (1 : ℝ)} := measurableSet_lt measurable_id measurable_const
      have hS3 : MeasurableSet {r : ℝ | (0 : ℝ) < v_fn r} := measurableSet_lt measurable_const hv
      have hS4 : MeasurableSet {r : ℝ | v_fn r < V} := measurableSet_lt hv measurable_const
      have hS_g : MeasurableSet {r : ℝ | 0 < r ∧ r < 1 ∧ 0 < v_fn r ∧ v_fn r < V} :=
        hS1.inter (hS2.inter (hS3.inter hS4))
      exact Measurable.ite hS_g
        (((measurable_id.pow_const _).mul ((measurable_const.add hu).pow_const _)).mul
          ((measurable_const.add hv).pow_const _))
        measurable_const
    have hfV_eq : ∀ z : ℂ × ℂ, fatOrliczWitness k V z =
        if ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0 then
          (psiMinFat k z / (‖psiMinFat k z‖ : ℂ)) * (g_V ‖z.1‖ : ℂ)
        else 0 := by
      intro z
      unfold fatOrliczWitness
      dsimp only [g_V]
      by_cases h1 : ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0
      · by_cases h2 : 0 < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧
            0 < Real.log (1 + Real.log (1 / ‖z.1‖)) ∧ Real.log (1 + Real.log (1 / ‖z.1‖)) < V
        · have hc_all : ‖z.1‖ ^ k = ‖z.2‖ ∧ 0 < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧
              0 < Real.log (1 + Real.log (1 / ‖z.1‖)) ∧
              Real.log (1 + Real.log (1 / ‖z.1‖)) < V ∧ psiMinFat k z ≠ 0 :=
            ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
          rw [if_pos hc_all, if_pos h1, if_pos h2]
        · have hc_not : ¬(‖z.1‖ ^ k = ‖z.2‖ ∧ 0 < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧
              0 < Real.log (1 + Real.log (1 / ‖z.1‖)) ∧
              Real.log (1 + Real.log (1 / ‖z.1‖)) < V ∧ psiMinFat k z ≠ 0) :=
            fun hc => h2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [if_neg hc_not, if_pos h1, if_neg h2]; simp
      · have hc_not : ¬(‖z.1‖ ^ k = ‖z.2‖ ∧ 0 < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧
            0 < Real.log (1 + Real.log (1 / ‖z.1‖)) ∧
            Real.log (1 + Real.log (1 / ‖z.1‖)) < V ∧ psiMinFat k z ≠ 0) :=
          fun hc => h1 ⟨hc.1, hc.2.2.2.2.2⟩
        rw [if_neg hc_not, if_neg h1]
    have hfV_norm : ∀ z : ℂ × ℂ, ‖fatOrliczWitness k V z‖ =
        if ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0 then g_V ‖z.1‖ else 0 := by
      intro z
      rw [hfV_eq z]
      split_ifs with hz
      · have hnz : 0 < ‖psiMinFat k z‖ := norm_pos_iff.mpr hz.2
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnz,
          div_self hnz.ne', one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hg_B ‖z.1‖).1]
      · simp
    have hfV_bm : IsBoundedMeas (fatOrliczWitness k V) := by
      have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
      have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
      have hS_z : MeasurableSet {z : ℂ × ℂ | ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0} :=
        (measurableSet_eq_fun (hfst.norm.pow_const k) hsnd.norm).inter
          (measurableSet_eq_fun hpsi_meas measurable_const).compl
      have hm_f : Measurable (fatOrliczWitness k V) := by
        rw [funext hfV_eq]
        exact Measurable.ite hS_z
          ((hpsi_meas.div (Complex.measurable_ofReal.comp hpsi_meas.norm)).mul
            (Complex.measurable_ofReal.comp (hgV_meas.comp hfst.norm)))
          measurable_const
      refine ⟨hm_f, B_g, hBg0.le, fun z => ?_⟩
      rw [hfV_norm z]; split_ifs
      · exact (hg_B ‖z.1‖).2
      · exact hBg0.le
    have hmod_le_C : (∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
        (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl := by
      have hp_m_pos : 0 < fatPMinus k := by linarith
      have hm_int : Measurable fun z : ℂ × ℂ => ENNReal.ofReal
          (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
            (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) :=
        ((hfV_bm.1.norm.pow_const _).mul
          ((measurable_const.add (measurable_posLog'.comp hfV_bm.1.norm)).pow_const _)).ennreal_ofReal
      calc
        (∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
            (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂μ)
            ≤ ENNReal.ofReal A_μ *
                ∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
                  (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂(fatHartogsSigma k) := by
              rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hhi le_rfl
        _ ≤ ENNReal.ofReal C_orl := by
              rw [lintegral_fatHartogsSigma hm_int]
              have he2_z : ∫⁻ x in hartogs2dParamCube,
                  ENNReal.ofReal x.1 *
                    ENNReal.ofReal (‖fatOrliczWitness k V (hartogs2dParamE2 x)‖ ^ fatPMinus k *
                      (1 + Real.posLog ‖fatOrliczWitness k V (hartogs2dParamE2 x)‖) ^ β) = 0 := by
                refine (setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_).trans
                  lintegral_zero
                have hneq : ‖(hartogs2dParamE2 x).1‖ ^ k ≠ ‖(hartogs2dParamE2 x).2‖ := by
                  dsimp [hartogs2dParamE2]
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1.1,
                    norm_exp_ofReal_mul_I, mul_one, norm_exp_ofReal_mul_I]
                  exact (pow_lt_one₀ hx.1.1.le hx.1.2 (by omega)).ne
                rw [hfV_norm]; split_ifs with hc
                · exact (hneq hc.1).elim
                · rw [Real.zero_rpow hp_m_pos.ne', zero_mul, ENNReal.ofReal_zero, mul_zero]
              rw [he2_z, add_zero]
              have he1_eq : ∫⁻ x in hartogs2dParamCube,
                  ENNReal.ofReal (x.1 ^ (k + 1)) *
                    ENNReal.ofReal (‖fatOrliczWitness k V (fatParamE1 k x)‖ ^ fatPMinus k *
                      (1 + Real.posLog ‖fatOrliczWitness k V (fatParamE1 k x)‖) ^ β) =
                  ∫⁻ x in hartogs2dParamCube,
                    ENNReal.ofReal ((g_V x.1) ^ (J / (J - D)) *
                      (1 + Real.posLog (g_V x.1)) ^ β * x.1 ^ (J - 1)) := by
                refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
                have hr0 : 0 < x.1 := hx.1.1
                have hn1 : ‖(fatParamE1 k x).1‖ = x.1 := by
                  dsimp [fatParamE1]
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
                    norm_exp_ofReal_mul_I, mul_one]
                have hn2 : ‖(fatParamE1 k x).2‖ = x.1 ^ k := by
                  dsimp [fatParamE1]
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k),
                    norm_exp_ofReal_mul_I, mul_one]
                have hpsi_nz : psiMinFat k (fatParamE1 k x) ≠ 0 := by
                  rw [← norm_ne_zero_iff]; unfold psiMinFat
                  rw [norm_fatMonomial_on_E1 hx]
                  exact (Real.rpow_pos_of_pos hr0 _).ne'
                have hc_on : ‖(fatParamE1 k x).1‖ ^ k = ‖(fatParamE1 k x).2‖ ∧
                    psiMinFat k (fatParamE1 k x) ≠ 0 := by
                  rw [hn1, hn2]; exact ⟨rfl, hpsi_nz⟩
                rw [hfV_norm, if_pos hc_on, hn1, ← hpm_JD,
                  ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
                congr 1
                have hpow_J : x.1 ^ (k + 1) = x.1 ^ (J - 1) := by
                  rw [← Real.rpow_natCast x.1 (k + 1)]; congr 1; dsimp [J]; push_cast; ring
                rw [hpow_J]; ring
              rw [he1_eq,
                lintegral_hartogs2dParamCube_radial
                  (fun r => ENNReal.ofReal ((g_V r) ^ (J / (J - D)) *
                    (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1)))
                  (((hgV_meas.pow_const _).mul
                    ((measurable_const.add (measurable_posLog'.comp hgV_meas)).pow_const _)).mul
                      (measurable_id.pow_const _)).ennreal_ofReal]
              calc
                ENNReal.ofReal A_μ *
                    (ENNReal.ofReal (4 * Real.pi ^ 2) *
                      ∫⁻ r in Ioo (0 : ℝ) 1,
                        ENNReal.ofReal ((g_V r) ^ (J / (J - D)) *
                          (1 + Real.posLog (g_V r)) ^ β * r ^ (J - 1)))
                    ≤ ENNReal.ofReal A_μ *
                        (ENNReal.ofReal (4 * Real.pi ^ 2) *
                          ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) / (α * (J / (J - D)) - 1))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmod_g zero_le) zero_le
                _ ≤ ENNReal.ofReal C_orl := by
                      rw [hpm_JD, ← ENNReal.ofReal_mul (by positivity),
                        ← ENNReal.ofReal_mul (by positivity)]
                      apply ENNReal.ofReal_le_ofReal
                      dsimp [C_orl]; linarith
    have hinner_ge : 4 * Real.pi ^ 2 * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, fatOrliczWitness k V z * star (phiMinFat μ k z) ∂μ‖ := by
      let gr : ℂ × ℂ → ℝ := fun z =>
        if ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0 then
          c_norm * g_V ‖z.1‖ * ‖psiMinFat k z‖
        else 0
      have hfst : Measurable (Prod.fst : ℂ × ℂ → ℂ) := measurable_fst
      have hsnd : Measurable (Prod.snd : ℂ × ℂ → ℂ) := measurable_snd
      have hS_z : MeasurableSet {z : ℂ × ℂ | ‖z.1‖ ^ k = ‖z.2‖ ∧ psiMinFat k z ≠ 0} :=
        (measurableSet_eq_fun (hfst.norm.pow_const k) hsnd.norm).inter
          (measurableSet_eq_fun hpsi_meas measurable_const).compl
      have hgr_m : Measurable gr := Measurable.ite hS_z
        (((hgV_meas.comp hfst.norm).const_mul c_norm).mul hpsi_meas.norm) measurable_const
      have hgr_nn : ∀ z, 0 ≤ gr z := fun z => by
        dsimp [gr]; split_ifs
        · exact mul_nonneg (mul_nonneg hc_pos.le (hg_B ‖z.1‖).1) (norm_nonneg _)
        · exact le_rfl
      have hpt : ∀ z, fatOrliczWitness k V z * star (phiMinFat μ k z) = (gr z : ℂ) := by
        intro z
        rw [hfV_eq z, hphi_def z]; dsimp [gr]
        split_ifs with hz
        · have hnz : (‖psiMinFat k z‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.2)
          rw [map_mul, Complex.conj_ofReal]
          calc
            (psiMinFat k z / (‖psiMinFat k z‖ : ℂ)) * (g_V ‖z.1‖ : ℂ) *
                ((c_norm : ℂ) * star (psiMinFat k z))
                = (c_norm : ℂ) * (g_V ‖z.1‖ : ℂ) *
                    ((psiMinFat k z * star (psiMinFat k z)) / (‖psiMinFat k z‖ : ℂ)) := by ring
            _ = (c_norm : ℂ) * (g_V ‖z.1‖ : ℂ) *
                  (((‖psiMinFat k z‖ : ℂ) ^ 2) / (‖psiMinFat k z‖ : ℂ)) := by
                  rw [show star (psiMinFat k z) = (starRingEnd ℂ) (psiMinFat k z) from rfl,
                    Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            _ = (c_norm : ℂ) * (g_V ‖z.1‖ : ℂ) * (‖psiMinFat k z‖ : ℂ) := by
                  congr 1; field_simp [hnz]
            _ = ((c_norm * g_V ‖z.1‖ * ‖psiMinFat k z‖ : ℝ) : ℂ) := by push_cast; ring
        · simp
      have hgr_int : Integrable gr μ := by
        refine (hphi_L1.norm.const_mul B_g).mono' hgr_m.aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (hgr_nn z)]
        dsimp [gr]; split_ifs
        · rw [hphi_norm]
          calc
            c_norm * g_V ‖z.1‖ * ‖psiMinFat k z‖
                ≤ c_norm * B_g * ‖psiMinFat k z‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hg_B ‖z.1‖).2 hc_pos.le) (norm_nonneg _)
            _ = B_g * (c_norm * ‖psiMinFat k z‖) := by ring
        · positivity
      have hl_ge : ENNReal.ofReal (4 * Real.pi ^ 2 * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α))) ≤
          ∫⁻ z, ENNReal.ofReal (gr z) ∂μ := by
        refine le_trans ?_ (lintegral_mono' hlo le_rfl)
        rw [lintegral_fatHartogsSigma hgr_m.ennreal_ofReal]
        refine le_trans ?_ le_self_add
        have hdeg_min : ((k / 2 : ℕ) : ℝ) + (k : ℝ) * ((-1 : ℤ) : ℝ) = -D := by
          have hi : ((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) = -((fatMinDeg k : ℤ)) := by
            unfold fatMinDeg; omega
          have hr : ((((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) : ℤ) : ℝ) =
              ((-((fatMinDeg k : ℤ)) : ℤ) : ℝ) := congrArg Int.cast hi
          dsimp [D]; push_cast at hr; exact hr
        have he1_eq : ∫⁻ x in hartogs2dParamCube,
            ENNReal.ofReal (x.1 ^ (k + 1)) * ENNReal.ofReal (gr (fatParamE1 k x)) =
            ∫⁻ x in hartogs2dParamCube,
              ENNReal.ofReal c_norm * ENNReal.ofReal (g_V x.1 * x.1 ^ (-D) * x.1 ^ (J - 1)) := by
          refine setLIntegral_congr_fun measurableSet_hartogs2dParamCube fun x hx => ?_
          have hr0 : 0 < x.1 := hx.1.1
          have hn1 : ‖(fatParamE1 k x).1‖ = x.1 := by
            dsimp [fatParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              norm_exp_ofReal_mul_I, mul_one]
          have hn2 : ‖(fatParamE1 k x).2‖ = x.1 ^ k := by
            dsimp [fatParamE1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k),
              norm_exp_ofReal_mul_I, mul_one]
          have hpsi_nz : psiMinFat k (fatParamE1 k x) ≠ 0 := by
            rw [← norm_ne_zero_iff]; unfold psiMinFat
            rw [norm_fatMonomial_on_E1 hx]; exact (Real.rpow_pos_of_pos hr0 _).ne'
          have hc_on : ‖(fatParamE1 k x).1‖ ^ k = ‖(fatParamE1 k x).2‖ ∧
              psiMinFat k (fatParamE1 k x) ≠ 0 := by rw [hn1, hn2]; exact ⟨rfl, hpsi_nz⟩
          dsimp [gr]; rw [if_pos hc_on, hn1]
          unfold psiMinFat
          rw [norm_fatMonomial_on_E1 hx, hdeg_min, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
            ← ENNReal.ofReal_mul hc_pos.le]
          congr 1
          have hpow_J : x.1 ^ (k + 1) = x.1 ^ (J - 1) := by
            rw [← Real.rpow_natCast x.1 (k + 1)]; congr 1; dsimp [J]; push_cast; ring
          rw [hpow_J]; ring
        rw [he1_eq,
          lintegral_hartogs2dParamCube_radial
            (fun r => ENNReal.ofReal c_norm * ENNReal.ofReal (g_V r * r ^ (-D) * r ^ (J - 1)))
            (((((hgV_meas.mul (measurable_id.pow_const _)).mul
              (measurable_id.pow_const _)).ennreal_ofReal)).const_mul _),
          lintegral_const_mul _
            (show Measurable fun r : ℝ => ENNReal.ofReal (g_V r * r ^ (-D) * r ^ (J - 1)) from
              ((hgV_meas.mul (measurable_id.pow_const _)).mul
                (measurable_id.pow_const _)).ennreal_ofReal)]
        have hint_rad : IntegrableOn (fun r : ℝ => g_V r * r ^ (-D) * r ^ (J - 1)) (Ioo (0 : ℝ) 1) := by
          have hexp_gt : J - 1 - D > -1 := by linarith
          refine (((integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp_gt).const_mul B_g).mono'
            ((hgV_meas.mul (measurable_id.pow_const _)).mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr0 : 0 < r := hr.1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hg_B r).1
            (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg hr0.le _))]
          calc
            g_V r * r ^ (-D) * r ^ (J - 1)
                = g_V r * (r ^ (-D) * r ^ (J - 1)) := by ring
            _ ≤ B_g * (r ^ (-D) * r ^ (J - 1)) :=
                mul_le_mul_of_nonneg_right (hg_B r).2 (by positivity)
            _ = B_g * r ^ (J - 1 - D) := by rw [← Real.rpow_add hr0]; congr 2; ring
        have hnn_rad : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun r : ℝ => g_V r * r ^ (-D) * r ^ (J - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact mul_nonneg (mul_nonneg (hg_B r).1 (Real.rpow_nonneg hr.1.le _))
            (Real.rpow_nonneg hr.1.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_rad hnn_rad, hpair_g]
        have hv_nn : 0 ≤ ((1 + V) ^ (1 - α) - 1) / (1 - α) := by
          have h1 : 1 ≤ (1 + V) ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
          exact div_nonneg (by linarith) (by linarith)
        rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        apply le_of_eq; congr 1; ring
      simp_rw [hpt]
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg hgr_nn)]
      have hl_eq := (ofReal_integral_eq_lintegral_ofReal hgr_int
        (Filter.Eventually.of_forall hgr_nn)).symm
      rw [hl_eq] at hl_ge
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgr_nn)).mp hl_ge
    exact ⟨hfV_bm, hmod_le_C, hinner_ge⟩
  -- Positive measure sublevel on `E_{2, k}` (`|z₁| ≥ 1/2, |z₂| = 1`): `‖phiMinFat μ k z‖ ≥ c_norm * (1/2)^k`
  set m_e2_half : ℝ := 3 * Real.pi ^ 2 / 2
  have hme2_pos : 0 < m_e2_half := by dsimp [m_e2_half]; positivity
  set c_phi_min : ℝ := c_norm * (1 / 2 : ℝ) ^ k
  have hcphi_pos : 0 < c_phi_min := by dsimp [c_phi_min]; positivity
  have hmeas_E2_sub : ENNReal.ofReal m_e2_half ≤ μ {z : ℂ × ℂ | c_phi_min ≤ ‖phiMinFat μ k z‖} := by
    have hS : MeasurableSet {z : ℂ × ℂ | c_phi_min ≤ ‖phiMinFat μ k z‖} :=
      measurableSet_le measurable_const hphi_meas.norm
    rw [← lintegral_indicator_one hS]
    refine le_trans ?_ (lintegral_mono' hlo le_rfl)
    rw [lintegral_fatHartogsSigma
      (show Measurable ({z | c_phi_min ≤ ‖phiMinFat μ k z‖}.indicator (1 : (ℂ × ℂ) → ℝ≥0∞)) from
        measurable_const.indicator hS)]
    refine le_trans ?_ le_add_self
    have hsub : ∫⁻ x in hartogs2dParamCube,
        (Ioo (1 / 2 : ℝ) 1).indicator (fun r => ENNReal.ofReal r) x.1 ≤
        ∫⁻ x in hartogs2dParamCube,
          ENNReal.ofReal x.1 *
            ({z | c_phi_min ≤ ‖phiMinFat μ k z‖}).indicator (1 : (ℂ × ℂ) → ℝ≥0∞)
              (hartogs2dParamE2 x) := by
      refine setLIntegral_mono' measurableSet_hartogs2dParamCube fun x hx => ?_
      by_cases hrx : x.1 ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hrx]
        have hmem_z : hartogs2dParamE2 x ∈ {z : ℂ × ℂ | c_phi_min ≤ ‖phiMinFat μ k z‖} := by
          change c_phi_min ≤ ‖phiMinFat μ k (hartogs2dParamE2 x)‖
          rw [hphi_norm]
          unfold psiMinFat
          rw [norm_fatMonomial_on_E2 hx, Real.rpow_natCast]
          dsimp [c_phi_min]
          refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
          calc
            (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (k / 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self k 2)
            _ ≤ x.1 ^ (k / 2) := pow_le_pow_left₀ (by norm_num) hrx.1.le _
        rw [indicator_of_mem hmem_z, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hrx]; exact zero_le
    refine le_trans ?_ hsub
    rw [lintegral_hartogs2dParamCube_radial
        (fun r => (Ioo (1 / 2 : ℝ) 1).indicator (fun s => ENNReal.ofReal s) r)
        (measurable_id.ennreal_ofReal.indicator measurableSet_Ioo),
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Ioo_inter_Ioo, max_eq_left (by norm_num), min_eq_left le_rfl,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint_id : IntervalIntegrable (fun s : ℝ => s) volume (1 / 2) 1 :=
      continuous_id.intervalIntegrable _ _
    have hnn_id : 0 ≤ᵐ[volume.restrict (Ioc (1 / 2 : ℝ) 1)] fun s : ℝ => s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change 0 ≤ s
      linarith [hs.1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id.1 hnn_id,
      ← intervalIntegral.integral_of_le (by norm_num), integral_id,
      ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; dsimp [m_e2_half]; ring
  have hDivWitness : ∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M < ENNReal.ofReal t * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖} ∧
        ENNReal.ofReal M <
          ENNReal.ofReal (t ^ fatPMinus k) * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖}) ∧
      ENNReal.ofReal M < eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) 1 μ ∧
      ENNReal.ofReal M <
        eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) (ENNReal.ofReal (fatPMinus k)) μ := by
    intro M hM
    have hm_pm_pos : 0 < m_e2_half ^ (1 / fatPMinus k) := Real.rpow_pos_of_pos hme2_pos _
    set t_tar : ℝ := max 1 (max ((M + 1) / m_e2_half + 1) ((M + 1) / m_e2_half ^ (1 / fatPMinus k) + 1))
    have ht_ge1 : 1 ≤ t_tar := le_max_left _ _
    have ht_pos : 0 < t_tar := zero_lt_one.trans_le ht_ge1
    set K_req : ℝ := (2 * t_tar / c_phi_min) / (4 * Real.pi ^ 2 * c_norm)
    have hK_pos : 0 < K_req := by dsimp [K_req]; positivity
    have h1a_pos : 0 < 1 - α := by linarith
    set W : ℝ := (1 - α) * K_req + 2
    have hW_gt1 : 1 < W := by dsimp [W]; linarith [mul_pos h1a_pos hK_pos]
    set V : ℝ := W ^ (1 / (1 - α))
    have hV_gt1 : 1 < V := by
      dsimp [V]
      calc (1 : ℝ) = 1 ^ (1 / (1 - α)) := by rw [Real.one_rpow]
        _ < W ^ (1 / (1 - α)) := Real.rpow_lt_rpow zero_le_one hW_gt1 (by positivity)
    refine ⟨V, hV_gt1, ?_⟩
    obtain ⟨_, _, hinner_V⟩ := horl_props (V := V) (β := 0) hV_gt1 le_rfl
      (by unfold fatBetaCrit; positivity)
    set Sf_V := fatRankOnePMin μ k (fatOrliczWitness k V)
    set c_V : ℝ := ‖∫ z, fatOrliczWitness k V z * star (phiMinFat μ k z) ∂μ‖
    have hcV_gt : 2 * t_tar < c_V * c_phi_min := by
      have hWV : W < (1 + V) ^ (1 - α) := by
        calc
          W = (W ^ (1 / (1 - α))) ^ (1 - α) := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h1a_pos.ne', Real.rpow_one]
          _ < (1 + V) ^ (1 - α) := Real.rpow_lt_rpow (by positivity) (by dsimp [V]; linarith) h1a_pos
      have hquot_gt : K_req < ((1 + V) ^ (1 - α) - 1) / (1 - α) := by
        rw [lt_div_iff₀ h1a_pos]; dsimp [W] at hWV; linarith
      have hmul1 := mul_lt_mul_of_pos_left hquot_gt (by positivity : 0 < 4 * Real.pi ^ 2 * c_norm)
      have heq1 : 4 * Real.pi ^ 2 * c_norm * K_req = 2 * t_tar / c_phi_min := by
        dsimp [K_req]; field_simp [Real.pi_ne_zero, hc_pos.ne']
      rw [heq1] at hmul1
      have hcV_ge : 2 * t_tar / c_phi_min < c_V := hmul1.trans_le hinner_V
      rwa [div_lt_iff₀ hcphi_pos] at hcV_ge
    have hmeas_ge : ENNReal.ofReal m_e2_half ≤ μ {z : ℂ × ℂ | t_tar < ‖Sf_V z‖} := by
      refine hmeas_E2_sub.trans (measure_mono fun z hz => ?_)
      change c_phi_min ≤ ‖phiMinFat μ k z‖ at hz
      change t_tar < ‖(∫ w, fatOrliczWitness k V w * star (phiMinFat μ k w) ∂μ) * phiMinFat μ k z‖
      rw [norm_mul]
      calc
        t_tar < 2 * t_tar := by linarith
        _ < c_V * c_phi_min := hcV_gt
        _ ≤ c_V * ‖phiMinFat μ k z‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have ht_m1 : M < t_tar * m_e2_half := by
      have hge : (M + 1) / m_e2_half + 1 ≤ t_tar := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_right hge hme2_pos.le
      have he : ((M + 1) / m_e2_half + 1) * m_e2_half = M + 1 + m_e2_half := by
        field_simp [hme2_pos.ne']
      linarith
    have ht_m2 : M < t_tar * m_e2_half ^ (1 / fatPMinus k) := by
      have hge : (M + 1) / m_e2_half ^ (1 / fatPMinus k) + 1 ≤ t_tar :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_right hge hm_pm_pos.le
      have he : ((M + 1) / m_e2_half ^ (1 / fatPMinus k) + 1) * m_e2_half ^ (1 / fatPMinus k) =
          M + 1 + m_e2_half ^ (1 / fatPMinus k) := by
        field_simp [hm_pm_pos.ne']
      linarith
    have hSf_meas : Measurable Sf_V := measurable_const.mul hphi_meas
    have hS_t : MeasurableSet {z : ℂ × ℂ | t_tar < ‖Sf_V z‖} :=
      measurableSet_lt measurable_const hSf_meas.norm
    refine ⟨⟨t_tar, ht_pos, ?_, ?_⟩, ?_, ?_⟩
    · calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_e2_half) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1
        _ = ENNReal.ofReal t_tar * ENNReal.ofReal m_e2_half := ENNReal.ofReal_mul ht_pos.le
        _ ≤ ENNReal.ofReal t_tar * μ {z | t_tar < ‖Sf_V z‖} :=
          mul_le_mul_of_nonneg_left hmeas_ge zero_le
    · have htrp : t_tar ≤ t_tar ^ fatPMinus k := by
        calc
          t_tar = t_tar ^ (1 : ℝ) := (Real.rpow_one t_tar).symm
          _ ≤ t_tar ^ fatPMinus k := Real.rpow_le_rpow_of_exponent_le ht_ge1 hp_m_gt1.le
      calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_e2_half) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1
        _ ≤ ENNReal.ofReal (t_tar ^ fatPMinus k * m_e2_half) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htrp hme2_pos.le)
        _ = ENNReal.ofReal (t_tar ^ fatPMinus k) * ENNReal.ofReal m_e2_half :=
          ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (t_tar ^ fatPMinus k) * μ {z | t_tar < ‖Sf_V z‖} :=
          mul_le_mul_of_nonneg_left hmeas_ge zero_le
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
        hSf_meas.aestronglyMeasurable, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      have hle1 : ENNReal.ofReal t_tar * μ {z | t_tar < ‖Sf_V z‖} ≤
          ∫⁻ z, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂μ := by
        calc
          ENNReal.ofReal t_tar * μ {z | t_tar < ‖Sf_V z‖}
              = ∫⁻ _z in {z | t_tar < ‖Sf_V z‖}, ENNReal.ofReal t_tar ∂μ := by simp [mul_comm]
          _ ≤ ∫⁻ z in {z | t_tar < ‖Sf_V z‖}, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂μ := by
                refine setLIntegral_mono' hS_t fun z hz => ?_
                rw [ENNReal.rpow_one, ← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
          _ ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ (1 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1).trans_le
        ((ENNReal.ofReal_mul ht_pos.le).trans_le
          ((mul_le_mul_of_nonneg_left hmeas_ge zero_le).trans hle1))
    · have hp_m0 : 0 < fatPMinus k := by linarith
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_m0).ne' ENNReal.ofReal_ne_top
        hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_m0.le]
      have hle_pm : ENNReal.ofReal (t_tar ^ fatPMinus k) * ENNReal.ofReal m_e2_half ≤
          ∫⁻ z, ‖Sf_V z‖ₑ ^ fatPMinus k ∂μ := by
        calc
          ENNReal.ofReal (t_tar ^ fatPMinus k) * ENNReal.ofReal m_e2_half
              ≤ ENNReal.ofReal (t_tar ^ fatPMinus k) * μ {z | t_tar < ‖Sf_V z‖} :=
                mul_le_mul_of_nonneg_left hmeas_ge zero_le
          _ = ∫⁻ _z in {z | t_tar < ‖Sf_V z‖}, ENNReal.ofReal (t_tar ^ fatPMinus k) ∂μ := by
                simp [mul_comm]
          _ ≤ ∫⁻ z in {z | t_tar < ‖Sf_V z‖}, ‖Sf_V z‖ₑ ^ fatPMinus k ∂μ := by
                refine setLIntegral_mono' hS_t fun z hz => ?_
                change t_tar < ‖Sf_V z‖ at hz
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le hz.le hp_m0.le)
          _ ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ fatPMinus k ∂μ := setLIntegral_le_lintegral _ _
      calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_e2_half ^ (1 / fatPMinus k)) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m2
        _ = (ENNReal.ofReal (t_tar ^ fatPMinus k) * ENNReal.ofReal m_e2_half) ^ (1 / fatPMinus k) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_pos (by positivity),
                Real.mul_rpow (by positivity) hme2_pos.le,
                ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp_m0.ne', Real.rpow_one]
        _ ≤ (∫⁻ z, ‖Sf_V z‖ₑ ^ fatPMinus k ∂μ) ^ (1 / fatPMinus k) :=
              ENNReal.rpow_le_rpow hle_pm (by positivity)
  have hUnboundedBelow : ∀ {p M : ℝ}, 1 ≤ p → p ≤ fatPMinus k → 0 ≤ M →
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
          eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ := by
    intro p M hp1 hp_le hM
    have hp0 : 0 < p := by linarith
    have hp_m0 : 0 < fatPMinus k := by linarith
    -- Uniform `L^p(μ)` bound on `fatOrliczWitness k V` (`β = 0` gives `∫ ‖f_V‖^{p_-} ≤ C_orl`)
    set B_in : ℝ := C_orl ^ (1 / fatPMinus k) * m_univ
    have hBin_pos : 0 < B_in := by dsimp [B_in]; positivity
    set M_big : ℝ := (M * B_in + 1) * m_univ + 1
    obtain ⟨V', hV'1, ⟨t, ht_pos, ht_gt, _⟩, _, _⟩ := hDivWitness M_big (by positivity)
    obtain ⟨hf_bm, hmod_0, _⟩ := horl_props (V := V') (β := 0) hV'1 le_rfl
      (by unfold fatBetaCrit; positivity)
    refine ⟨fatOrliczWitness k V', hf_bm, ?_⟩
    -- Bound `eLpNorm (fatOrliczWitness k V') p μ ≤ ENNReal.ofReal B_in` via Hölder `(p_- / p)`
    have hf_pm_le : ∫⁻ z, ‖fatOrliczWitness k V' z‖ₑ ^ fatPMinus k ∂μ ≤ ENNReal.ofReal C_orl := by
      refine (lintegral_congr fun z => ?_).trans_le hmod_0
      rw [Real.rpow_zero, mul_one, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
    have hf_lp_le : eLpNorm (fatOrliczWitness k V') (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B_in := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hf_bm.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      rcases lt_or_eq_of_le hp_le with hp_lt | rfl
      · set r_q : ℝ := fatPMinus k / p
        have hrq_gt1 : 1 < r_q := by dsimp [r_q]; rw [one_lt_div hp0]; exact hp_lt
        set r_q' : ℝ := r_q / (r_q - 1)
        have hpq_r : r_q.HolderConjugate r_q' := by
          rw [Real.holderConjugate_iff]
          refine ⟨hrq_gt1, ?_⟩
          dsimp [r_q']; field_simp [(show r_q ≠ 0 by positivity), (show r_q - 1 ≠ 0 by linarith)]; ring
        have hcs : ∫⁻ z, ‖fatOrliczWitness k V' z‖ₑ ^ p ∂μ ≤
            (ENNReal.ofReal C_orl) ^ (1 / r_q) * (ENNReal.ofReal m_univ) ^ (1 / r_q') := by
          calc
            ∫⁻ z, ‖fatOrliczWitness k V' z‖ₑ ^ p ∂μ
                = ∫⁻ z, (‖fatOrliczWitness k V' z‖ₑ ^ p) * 1 ∂μ := by simp
            _ ≤ (∫⁻ z, (‖fatOrliczWitness k V' z‖ₑ ^ p) ^ r_q ∂μ) ^ (1 / r_q) *
                  (∫⁻ _z, (1 : ℝ≥0∞) ^ r_q' ∂μ) ^ (1 / r_q') :=
                ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq_r
                  (hf_bm.1.eNorm.pow_const p).aemeasurable aemeasurable_const
            _ ≤ (ENNReal.ofReal C_orl) ^ (1 / r_q) * (ENNReal.ofReal m_univ) ^ (1 / r_q') := by
                refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by positivity))
                  (ENNReal.rpow_le_rpow ?_ (by positivity))
                · refine (lintegral_congr fun z => ?_).trans_le hf_pm_le
                  rw [← ENNReal.rpow_mul]
                  congr 1; dsimp [r_q]; field_simp [hp0.ne']
                · simp only [ENNReal.one_rpow, lintegral_one]
                  rw [← ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne]
                  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        calc
          (∫⁻ z, ‖fatOrliczWitness k V' z‖ₑ ^ p ∂μ) ^ (1 / p)
              ≤ ((ENNReal.ofReal C_orl) ^ (1 / r_q) * (ENNReal.ofReal m_univ) ^ (1 / r_q')) ^ (1 / p) :=
                ENNReal.rpow_le_rpow hcs (by positivity)
          _ ≤ ENNReal.ofReal B_in := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                  ENNReal.ofReal_rpow_of_pos hCorl_pos, ENNReal.ofReal_rpow_of_pos hmuniv_pos,
                  ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have he1 : 1 / r_q * (1 / p) = 1 / fatPMinus k := by
                  dsimp [r_q]; field_simp [hp0.ne', hp_m0.ne']
                have he2 : 1 / r_q' * (1 / p) ≤ 1 := by
                  have h1 : 1 / r_q' ≤ 1 := by
                    dsimp [r_q']; rw [one_div_div]
                    exact div_le_one (by linarith) |>.mpr (by linarith)
                  have h2 : 1 / p ≤ 1 := div_le_one hp0 |>.mpr hp1
                  exact mul_le_one₀ h1 (by positivity) h2
                rw [he1]
                dsimp [B_in]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc
                  m_univ ^ (1 / r_q' * (1 / p)) ≤ m_univ ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he2
                  _ = m_univ := Real.rpow_one _
      · calc
          (∫⁻ z, ‖fatOrliczWitness k V' z‖ₑ ^ fatPMinus k ∂μ) ^ (1 / fatPMinus k)
              ≤ (ENNReal.ofReal C_orl) ^ (1 / fatPMinus k) :=
                ENNReal.rpow_le_rpow hf_pm_le (by positivity)
          _ = ENNReal.ofReal (C_orl ^ (1 / fatPMinus k)) := ENNReal.ofReal_rpow_of_pos hCorl_pos
          _ ≤ ENNReal.ofReal B_in := by
                apply ENNReal.ofReal_le_ofReal; dsimp [B_in]
                calc
                  C_orl ^ (1 / fatPMinus k) = C_orl ^ (1 / fatPMinus k) * 1 := (mul_one _).symm
                  _ ≤ C_orl ^ (1 / fatPMinus k) * m_univ :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    -- Lower bound `eLpNorm (Sf_V') p μ` from `ht_gt : ENNReal.ofReal M_big < ENNReal.ofReal t * μ A`
    set Sf := fatRankOnePMin μ k (fatOrliczWitness k V')
    have hSf_meas : Measurable Sf := measurable_const.mul hphi_meas
    set A_t := {z : ℂ × ℂ | t < ‖Sf z‖}
    have hAt_meas : MeasurableSet A_t := measurableSet_lt measurable_const hSf_meas.norm
    have hAt_le_univ : μ A_t ≤ ENNReal.ofReal m_univ := by
      calc
        μ A_t ≤ μ Set.univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (μ Set.univ).toReal := (ENNReal.ofReal_toReal (measure_lt_top μ _).ne).symm
        _ ≤ ENNReal.ofReal m_univ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hSf_ge : ENNReal.ofReal (M * B_in + 1) ≤ eLpNorm Sf (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      have hmA_fin : μ A_t < ⊤ := measure_lt_top μ A_t
      set mA : ℝ := (μ A_t).toReal
      have hmA_le : mA ≤ m_univ := by
        rw [← ENNReal.ofReal_le_ofReal_iff hmuniv_pos.le, ENNReal.ofReal_toReal hmA_fin.ne]
        exact hAt_le_univ
      have htmA_gt : M_big < t * mA := by
        rw [← ENNReal.ofReal_toReal hmA_fin.ne, ← ENNReal.ofReal_mul ht_pos.le] at ht_gt
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt ht_gt))).mp ht_gt
      have hmA_pos : 0 < mA := by
        by_contra hc
        have h0 : mA = 0 := le_antisymm (not_lt.mp hc) ENNReal.toReal_nonneg
        rw [h0, mul_zero] at htmA_gt
        dsimp [M_big] at htmA_gt; linarith [mul_nonneg (by positivity : 0 ≤ M * B_in + 1) hmuniv_pos.le]
      have hprod_gt : M * B_in + 1 < t * mA ^ (1 / p) := by
        have h1 : mA / m_univ ≤ mA ^ (1 / p) := by
          have hq1 : mA / m_univ ≤ 1 := div_le_one hmuniv_pos |>.mpr hmA_le
          calc
            mA / m_univ = (mA / m_univ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (mA / m_univ) ^ (1 / p) :=
                Real.rpow_le_rpow_of_exponent_ge (div_pos hmA_pos hmuniv_pos) hq1
                  (div_le_one hp0 |>.mpr hp1)
            _ ≤ mA ^ (1 / p) := by
                rw [Real.div_rpow hmA_pos.le hmuniv_pos.le]
                exact div_le_self (by positivity) (Real.one_le_rpow (le_max_left _ _) (by positivity))
        have h2 : M * B_in + 1 < t * (mA / m_univ) := by
          have hd : M_big / m_univ < t * (mA / m_univ) := by
            have := div_lt_div_of_pos_right htmA_gt hmuniv_pos
            rwa [mul_div_assoc] at this
          have hl : M * B_in + 1 < M_big / m_univ := by
            dsimp [M_big]; rw [lt_div_iff₀ hmuniv_pos]; linarith
          exact hl.trans hd
        exact h2.trans_le (mul_le_mul_of_nonneg_left h1 ht_pos.le)
      have hcheb : ENNReal.ofReal (t ^ p * mA) ≤ ∫⁻ z, ‖Sf z‖ₑ ^ p ∂μ := by
        calc
          ENNReal.ofReal (t ^ p * mA)
              = ENNReal.ofReal (t ^ p) * μ A_t := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hmA_fin.ne]
          _ = ∫⁻ _z in A_t, ENNReal.ofReal (t ^ p) ∂μ := by simp [mul_comm]
          _ ≤ ∫⁻ z in A_t, ‖Sf z‖ₑ ^ p ∂μ := by
                refine setLIntegral_mono' hAt_meas fun z hz => ?_
                change t < ‖Sf z‖ at hz
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le hz.le hp0.le)
          _ ≤ ∫⁻ z, ‖Sf z‖ₑ ^ p ∂μ := setLIntegral_le_lintegral _ _
      calc
        ENNReal.ofReal (M * B_in + 1)
            ≤ ENNReal.ofReal (t * mA ^ (1 / p)) := ENNReal.ofReal_le_ofReal hprod_gt.le
        _ = (ENNReal.ofReal (t ^ p * mA)) ^ (1 / p) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) hmA_pos.le,
                ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (∫⁻ z, ‖Sf z‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hcheb (by positivity)
    calc
      ENNReal.ofReal M * eLpNorm (fatOrliczWitness k V') (ENNReal.ofReal p) μ
          ≤ ENNReal.ofReal M * ENNReal.ofReal B_in := mul_le_mul_of_nonneg_left hf_lp_le zero_le
      _ = ENNReal.ofReal (M * B_in) := (ENNReal.ofReal_mul hM).symm
      _ < ENNReal.ofReal (M * B_in + 1) :=
            ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
      _ ≤ eLpNorm Sf (ENNReal.ofReal p) μ := hSf_ge
  exact ⟨⟨C_orl, hCorl_pos, fun hV hβ0 hβ_hi => ⟨(horl_props hV hβ0 hβ_hi).1, (horl_props hV hβ0 hβ_hi).2.1⟩⟩,
    hDivWitness, hUnboundedBelow⟩

/-- **Unified Unconditional Lower-Bound, Blow-Up, and Critical Orlicz Theorem on `bℍ_{(k)}`:**
Holds for EVERY finite measure `μ` on `ℂ × ℂ` commensurate with `fatHartogsSigma k`
(`fatHartogsSigma k ≤ μ ≤ ENNReal.ofReal A_μ • fatHartogsSigma k`, `1 ≤ A_μ`), in particular
simultaneously for `dσ_{(k)}` (`A_μ = 1`) and Euclidean `dℋ³` (`A_μ = √(1 + k²)`). -/
theorem fatRankOnePMin_unconditional_endpoints {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ] {A_μ : ℝ} (hA : 1 ≤ A_μ)
    (hlo : fatHartogsSigma k ≤ μ) (hhi : μ ≤ ENNReal.ofReal A_μ • fatHartogsSigma k) :
    (∫⁻ z, ‖phiMinFat μ k z‖ₑ ^ (2 : ℝ) ∂μ = 1 ∧
      (∀ f g, IsBoundedMeas f → IsBoundedMeas g →
        ∫ z, fatRankOnePMin μ k f z * star (g z) ∂μ =
          ∫ z, f z * star (fatRankOnePMin μ k g z) ∂μ) ∧
      (∀ f, IsBoundedMeas f →
        ∫⁻ z, ‖fatRankOnePMin μ k f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < fatPPlus k →
      ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, fatPMinus k < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2)) ≤ M) ∧
    (∀ {p : ℝ}, fatPPlus k ≤ p →
      IsBoundedMeas (fatTopWitness k) ∧
        eLpNorm (fatRankOnePMin μ k (fatTopWitness k)) (ENNReal.ofReal p) μ = ⊤) ∧
    ((∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ fatBetaCrit k →
        IsBoundedMeas (fatOrliczWitness k V) ∧
        (∫⁻ z, ENNReal.ofReal (‖fatOrliczWitness k V z‖ ^ fatPMinus k *
            (1 + Real.posLog ‖fatOrliczWitness k V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl) ∧
      (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
        (∃ t > (0 : ℝ),
          ENNReal.ofReal M < ENNReal.ofReal t * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖} ∧
          ENNReal.ofReal M <
            ENNReal.ofReal (t ^ fatPMinus k) * μ {z | t < ‖fatRankOnePMin μ k (fatOrliczWitness k V) z‖}) ∧
        ENNReal.ofReal M < eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) 1 μ ∧
        ENNReal.ofReal M <
          eLpNorm (fatRankOnePMin μ k (fatOrliczWitness k V)) (ENNReal.ofReal (fatPMinus k)) μ) ∧
      (∀ {p M : ℝ}, 1 ≤ p → p ≤ fatPMinus k → 0 ≤ M →
        ∃ f : ℂ × ℂ → ℂ, IsBoundedMeas f ∧
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
            eLpNorm (fatRankOnePMin μ k f) (ENNReal.ofReal p) μ)) := by
  obtain ⟨hc1, hc2, hc3, hc4, ⟨c_norm, hc_pos, hphi_meas, hphi_def, hphi_norm, hphi_L1⟩⟩ :=
    fatRankOnePMin_blowup_part hk μ hA hlo hhi
  exact ⟨hc1, hc2, hc3, hc4,
    fatRankOnePMin_orlicz_part hk μ hA hlo hhi hc_pos hphi_meas hphi_def hphi_norm hphi_L1⟩

/-- **Conditional Upper Synthesis on `bℍ_{(k)}` (from `L²` Contractivity + Weak-Type `(p_+(k), p_+(k))`):**
Applies to ANY self-adjoint operator `S` on `(bℍ_{(k)}, μ)` (`for both dσ_{(k)} and Euclidean dℋ³`)
satisfying `L²` contractivity and weak-type `(p_+(k), p_+(k))`, proving matching two-sided
`(p_+(k) - p)^{-m_k/(k+2)}` and `(p - p_-(k))^{-m_k/(k+2)}` upper bounds, Lorentz
`L^{p_-(k), 1}(μ) → L^{p_-(k)}(μ)` boundedness, and Zygmund–Orlicz characterization
`β > fatBetaCrit k = m_k / (k + 2 - m_k)`. -/
theorem fatHartogs_upper_bounds_of_weakType {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ] (S : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ))
    (hS_meas : ∀ f, IsBoundedMeas f → Measurable (S f))
    (hS_sub : ∀ f, IsBoundedMeas f → ∀ t > (0 : ℝ), ∀ᵐ z ∂μ,
      ‖S f z‖ ≤ ‖S ({w | t < ‖f w‖}.indicator f) z‖ + ‖S ({w | ‖f w‖ ≤ t}.indicator f) z‖)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ z, S f z * star (g z) ∂μ = ∫ z, f z * star (S g z) ∂μ)
    (hL2 : ∀ g, IsBoundedMeas g →
      ∫⁻ z, ‖S g z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂μ)
    {C_k : ℝ} (hC : 0 ≤ C_k)
    (hweak : ∀ g, IsBoundedMeas g → ∀ t > (0 : ℝ),
      μ {z | t < ‖S g z‖} ≤
        ENNReal.ofReal (C_k / t ^ fatPPlus k) * ∫⁻ z, ‖g z‖ₑ ^ fatPPlus k ∂μ) :
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < fatPPlus k → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_plus * (fatPPlus k - p) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
          eLpNorm f (ENNReal.ofReal p) μ) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, fatPMinus k < p → p ≤ 2 → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_minus * (p - fatPMinus k) ^ (-(fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
          eLpNorm f (ENNReal.ofReal p) μ) ∧
    (∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal (fatPMinus k)) μ ≤
        ENNReal.ofReal (C_k ^ ((fatMinDeg k : ℝ) / ((k : ℝ) + 2))) *
          (ENNReal.ofReal (fatPMinus k) *
            ∫⁻ lam in Ioi (0 : ℝ),
              (μ {z | lam < ‖f z‖}) ^ (((k : ℝ) + 2 - (fatMinDeg k : ℝ)) / ((k : ℝ) + 2)))) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(fatPPlus k - 1))) (Ioi (0 : ℝ)) ↔
      fatBetaCrit k < β) := by
  obtain ⟨_, hp_p_gt2, hp_m_conj, hbeta_eq⟩ := fatExponents_basic hk
  have hm_pos : (0 : ℝ) < (fatMinDeg k : ℝ) := Nat.cast_pos.mpr (fatMinDeg_pos hk)
  have hinv_pp : -1 / fatPPlus k = -(fatMinDeg k : ℝ) / ((k : ℝ) + 2) := by
    unfold fatPPlus; field_simp [hm_pos.ne']
  have hpos_pp : 1 / fatPPlus k = (fatMinDeg k : ℝ) / ((k : ℝ) + 2) := by
    unfold fatPPlus; field_simp [hm_pos.ne']
  have hlor_exp : (fatPPlus k - 1) / fatPPlus k =
      ((k : ℝ) + 2 - (fatMinDeg k : ℝ)) / ((k : ℝ) + 2) := by
    unfold fatPPlus; field_simp [hm_pos.ne']
  obtain ⟨_, ⟨K_plus, hKp, hup⟩, ⟨K_minus, hKm, hlo⟩⟩ :=
    selfAdjoint_marcinkiewicz_two_sided_upper μ S hS_meas hS_sub hS_symm hL2 hp_p_gt2 hC hweak
  have hS_map : ∀ f, IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) μ := by
    intro f hf
    have hsm := hS_meas f hf
    refine ⟨hsm, ⟨hsm.aestronglyMeasurable, ?_⟩⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ z, ‖S f z‖ₑ ∂μ = ∫⁻ z, ‖S f z‖ₑ * 1 ∂μ := by simp
      _ ≤ (∫⁻ z, ‖S f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ _z, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hsm.eNorm.aemeasurable aemeasurable_const
      _ ≤ (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ)) :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hL2 f hf) (by positivity))
            (ENNReal.rpow_le_rpow (by simp) (by positivity))
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf.lintegral_rpow_lt_top μ (by norm_num)).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top μ Set.univ).ne)
  have hlor := lorentz_duality_bound_of_weakType μ S hS_map hS_symm (by linarith : 1 < fatPPlus k)
    hC hweak
  refine ⟨⟨K_plus, hKp, ?_⟩, ⟨K_minus, hKm, ?_⟩, ?_, ?_⟩
  · intro p hp2 hpp f hf
    rw [← hinv_pp]; exact hup hp2 hpp f hf
  · intro p hpm hp2 f hf
    rw [← hinv_pp, hp_m_conj]
    rw [hp_m_conj] at hpm
    exact hlo hpm hp2 f hf
  · intro f hf
    have hb := hlor f hf
    rwa [← hp_m_conj, hpos_pp, hlor_exp] at hb
  · intro β
    rw [zygmund_orlicz_integrable_iff (by linarith : 1 < fatPPlus k), ← hbeta_eq]

end HartogsSzegoParity
