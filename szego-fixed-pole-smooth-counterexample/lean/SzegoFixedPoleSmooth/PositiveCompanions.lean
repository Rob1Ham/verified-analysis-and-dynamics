import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positive Companion Results: Ball Cavity Removal, Circular Mode Summability, and Bidisc Contrast

This module formalizes the positive companion results (§6, Theorem 1.5 of the accompanying white paper):
1. **Smooth Interior Cavity Removal in the Complex Unit Ball `B ⊂ ℂⁿ` (`2 ≤ n`):**
   - Sharp ball Szegő kernel upper bound `‖S_B(z, η)‖ ≤ 1 / (A (1 - R)ⁿ)` (`‖z‖ ≤ 1, ‖η‖ ≤ R < 1`)
     and matching fixed-pole lower bound on `‖z‖ < 1`;
   - Exact cavity reproducing-kernel identity `g(z) = S_B(z, w) - ∫_{∂K} S_B(z, η) g(η) dσ_K(η)` (`‖z‖ < 1`)
     and automatic `L²(∂K)` evaluation bound `∫_{∂K} ‖g(η)‖² dσ_K ≤ 1 / (A (1 - ‖w‖²)ⁿ)`;
   - Uniform fixed-pole bound across `‖z‖ < 1`:
     `‖g(z)‖ ≤ 1 / (A (1 - ‖w‖)ⁿ) + √A_K / (A (1 - R)ⁿ √(A (1 - ‖w‖²)ⁿ))`.
2. **Circular-Domain Homogeneous Mode Convergence (`n : ℕ, t > 1`):**
   - Unconditional polynomial-geometric summability `Summable (fun j : ℕ => ((1 + j) ^ n) / t ^ j)`;
   - Uniform Weierstrass M-test continuity on `closure D` and explicit fixed-pole bound
     `‖S_D(z, w)‖ ≤ C_D * M_{tw} * ∑' j : ℕ, ((1 + j) ^ n) / t ^ j`.
3. **Topological-Boundary Bidisc Fixed-Pole Bound:**
   - Unconditional compact algebraic reduction of the 4-term topological-boundary bidisc Szegő
     integrand and uniform fixed-pole bound `1 / (4 π² (1 - ‖w₁‖)² (1 - ‖w₂‖)²)` across the closed
     bidisc `‖z₁‖ ≤ 1, ‖z₂‖ ≤ 1`.
-/

noncomputable section

open Set MeasureTheory Filter Real intervalIntegral Metric
open scoped ComplexConjugate Topology InnerProductSpace

namespace SzegoFixedPoleSmooth

/-! ## 1. Smooth Interior Cavity Removal in the Complex Unit Ball `B ⊂ ℂⁿ` -/

/-- Euclidean-surface-normalized Szegő kernel `S_B(z, η) = A⁻¹ (1 - ⟨z, η⟩)⁻ⁿ` of the unit ball in
`ℂⁿ` (note `inner ℂ η z = ∑_k conj(η_k) z_k` is linear in `z` and conjugate-linear in `η`). -/
def ballSzegoKernel {n : ℕ} (A : ℝ) (z η : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((A : ℂ)⁻¹) * ((1 - inner ℂ η z)⁻¹ ^ n)

private lemma one_sub_le_norm_one_sub {q : ℂ} {u : ℝ} (h : ‖q‖ ≤ u) :
    1 - u ≤ ‖(1 : ℂ) - q‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) q
  rw [norm_one] at htri
  linarith

theorem ballSzegoKernel_conj_symm {n : ℕ} (A : ℝ) (z η : EuclideanSpace ℂ (Fin n)) :
    conj (ballSzegoKernel A z η) = ballSzegoKernel A η z := by
  unfold ballSzegoKernel
  simp [inner_conj_symm]

theorem ballSzegoKernel_diag {n : ℕ} {A : ℝ} (w : EuclideanSpace ℂ (Fin n)) :
    ballSzegoKernel A w w = (((A * (1 - ‖w‖ ^ 2) ^ n)⁻¹ : ℝ) : ℂ) := by
  unfold ballSzegoKernel
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  simp only [mul_inv_rev, inv_pow]
  exact mul_comm _ _

/-- Upper bound `‖S_B(z, η)‖ ≤ 1 / (A (1 - R)ⁿ)` for `‖z‖ ≤ 1`, `‖η‖ ≤ R < 1`, `A > 0`. -/
theorem ballSzegoKernel_upper_bound {n : ℕ} {A R : ℝ} (hA : 0 < A)
    {z η : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ ≤ 1) (hη : ‖η‖ ≤ R) (hR : R < 1) :
    ‖ballSzegoKernel A z η‖ ≤ 1 / (A * (1 - R) ^ n) := by
  unfold ballSzegoKernel
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  have hcs : ‖inner ℂ η z‖ ≤ R := by
    calc ‖inner ℂ η z‖
      _ ≤ ‖η‖ * ‖z‖ := norm_inner_le_norm η z
      _ ≤ R * 1 := mul_le_mul hη hz (norm_nonneg z) (le_trans (norm_nonneg η) hη)
      _ = R := mul_one R
  have hden : 1 - R ≤ ‖(1 : ℂ) - inner ℂ η z‖ := one_sub_le_norm_one_sub hcs
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
      norm_pow, norm_inv, inv_pow, ← mul_inv, ← one_div]
  exact one_div_le_one_div_of_le (mul_pos hA (pow_pos h1R n)) (by gcongr)

/-- Sharpness of the fixed-pole ball Szegő bound `1 / (A (1 - ‖w‖)ⁿ)` on the open unit ball `‖z‖ < 1`. -/
theorem ballSzegoKernel_sharp_on_open_ball {n : ℕ} {A : ℝ} (hA : 0 < A)
    (w : EuclideanSpace ℂ (Fin n)) (hw : ‖w‖ < 1) {C : ℝ}
    (hC : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ < 1 → ‖ballSzegoKernel A z w‖ ≤ C) :
    1 / (A * (1 - ‖w‖) ^ n) ≤ C := by
  by_cases hw0 : w = 0
  · subst hw0
    have h0 := hC 0 (by simp)
    unfold ballSzegoKernel at h0
    simpa [abs_of_pos hA, one_div] using h0
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let u : EuclideanSpace ℂ (Fin n) := (((‖w‖)⁻¹ : ℝ) : ℂ) • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
  have hui : inner ℂ w u = (‖w‖ : ℂ) := by
    simp only [u, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    norm_cast
  have hray : ∀ t : ℝ, 0 < t → t < 1 → 1 / (A * (1 - t * ‖w‖) ^ n) ≤ C := by
    intro t ht0 ht1
    have hzt : ‖((t : ℂ) • u)‖ < 1 := by
      simpa [norm_smul, hu, abs_of_pos ht0] using ht1
    have h := hC ((t : ℂ) • u) hzt
    unfold ballSzegoKernel at h
    rw [inner_smul_right, hui] at h
    have hp : 0 < 1 - t * ‖w‖ := by nlinarith [mul_pos (sub_pos.mpr ht1) hn]
    have hsub_cast : (1 : ℂ) - (t : ℂ) * (‖w‖ : ℂ) = ((1 - t * ‖w‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hsub_cast, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
        norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        inv_pow, ← mul_inv, ← one_div] at h
    exact h
  have hcont : ContinuousAt (fun t : ℝ => 1 / (A * (1 - t * ‖w‖) ^ n)) 1 := by
    have hden : ContinuousAt (fun t : ℝ => A * (1 - t * ‖w‖) ^ n) 1 :=
      continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow n)
    refine continuousAt_const.div hden ?_
    simp only [one_mul]
    exact mul_ne_zero hA.ne' (pow_ne_zero n (sub_pos.mpr hw).ne')
  have hlim : Tendsto (fun t : ℝ => 1 / (A * (1 - t * ‖w‖) ^ n)) (𝓝[<] 1)
      (𝓝 (1 / (A * (1 - ‖w‖) ^ n))) := by
    simpa [one_mul] using hcont.continuousWithinAt.tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t hlt hpos
  exact hray t hpos hlt

/-- Elementary finite-measure `L¹`-to-`L²` Cauchy–Schwarz inequality on `(dK, σ_K)`:
`∫ η in dK, φ η ∂σ_K ≤ √(σ_K.real dK) * √(∫ η in dK, (φ η)² ∂σ_K)`. -/
private lemma setIntegral_le_sqrt_measure_mul_sqrt_sq {α : Type*} [MeasurableSpace α]
    {σ : Measure α} {s : Set α} (hs : MeasurableSet s) (hfin : σ s ≠ ⊤)
    {φ : α → ℝ} (hφ_nn : ∀ x ∈ s, 0 ≤ φ x)
    (hφ1 : IntegrableOn φ s σ) (hφ2 : IntegrableOn (fun x => φ x ^ 2) s σ) :
    (∫ x in s, φ x ∂σ) ≤ Real.sqrt ((σ s).toReal) * Real.sqrt (∫ x in s, φ x ^ 2 ∂σ) := by
  have : Fact (σ s < ⊤) := ⟨hfin.lt_top⟩
  have : IsFiniteMeasure (σ.restrict s) := isFiniteMeasure_restrict.mpr hfin
  set A_s := (σ s).toReal
  set I₁ := ∫ x in s, φ x ∂σ
  set I₂ := ∫ x in s, φ x ^ 2 ∂σ
  have hA_nn : 0 ≤ A_s := ENNReal.toReal_nonneg
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg hs hφ_nn
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg hs (fun x _ => sq_nonneg (φ x))
  by_cases hA0 : A_s = 0
  · have hμ0 : σ s = 0 := (ENNReal.toReal_eq_zero_iff (σ s)).mp hA0 |>.resolve_right hfin
    have hrest0 : σ.restrict s = 0 := Measure.restrict_eq_zero.mpr hμ0
    have hI₁0 : I₁ = 0 := by simp [I₁, hrest0]
    rw [hI₁0, hA0, Real.sqrt_zero, zero_mul]
  · have hA_pos : 0 < A_s := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    set c := I₁ / A_s
    -- Expand 0 ≤ ∫_s (φ x - c)² ∂σ = I₂ - 2 c I₁ + c² A_s
    have hconst_int : IntegrableOn (fun _ : α => c ^ 2) s σ := integrableOn_const hfin
    have hexp : ∀ x : α, (φ x - c) ^ 2 = φ x ^ 2 - 2 * c * φ x + c ^ 2 := fun x => by ring
    have hsq_int : IntegrableOn (fun x => (φ x - c) ^ 2) s σ := by
      simp_rw [hexp]
      exact (hφ2.sub (hφ1.const_mul (2 * c))).add hconst_int
    have h0_le : 0 ≤ ∫ x in s, (φ x - c) ^ 2 ∂σ :=
      setIntegral_nonneg hs (fun x _ => sq_nonneg _)
    have heval : (∫ x in s, (φ x - c) ^ 2 ∂σ) = I₂ - I₁ ^ 2 / A_s := by
      simp_rw [hexp]
      have hdiff_int : IntegrableOn (fun x => φ x ^ 2 - 2 * c * φ x) s σ :=
        hφ2.sub (hφ1.const_mul (2 * c))
      rw [integral_add hdiff_int hconst_int,
          integral_sub hφ2 (hφ1.const_mul (2 * c)),
          MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
      have hreal : σ.real s = A_s := rfl
      rw [hreal]
      simp only [c, I₁, I₂]
      field_simp [hA_pos.ne']
      ring
    rw [heval] at h0_le
    have hsq_le : I₁ ^ 2 ≤ (Real.sqrt A_s * Real.sqrt I₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hI₂_nn, mul_comm]
      have hdiv : I₁ ^ 2 / A_s ≤ I₂ := by linarith
      exact (div_le_iff₀ hA_pos).mp hdiv
    have hrhs_nn : 0 ≤ Real.sqrt A_s * Real.sqrt I₂ := by positivity
    nlinarith

/-- **Smooth Interior Cavity Removal Identity and Uniform Bound (Theorem 1.5(a)):**
Let `2 ≤ n`, `A > 0`, `0 ≤ R < 1`, `dK ⊆ closedBall 0 R` measurable with `σ_K dK ≠ ⊤`, and
`‖w‖ < 1`. Suppose `g : EuclideanSpace ℂ (Fin n) → ℂ` (the Hartogs extension of `S_{B \ K}(·, w)`
to `B`) satisfies:
1. Ball reproducing `∫ η, g η * conj (S_B η z) ∂σ_B = g z` (`∀ z` with `‖z‖ < 1`),
2. Self-reproducing of `S_B(·, w)` at `w`: `∫ η, ‖S_B η w‖² ∂σ_B = (S_B w w).re`,
3. Cavity reproducing on `S_B(·, z)` (`∀ z` with `‖z‖ < 1`):
   `(∫ η, S_B η z * conj (g η) ∂σ_B) + (∫ η in dK, S_B η z * conj (g η) ∂σ_K) = S_B w z`, and
4. Cavity self-reproducing of `g` at `w`:
   `(∫ η, ‖g η‖² ∂σ_B) + (∫ η in dK, ‖g η‖² ∂σ_K) = (g w).re`.
Then:
- Exact cavity kernel identity: `∀ z, ‖z‖ < 1 → g z = S_B z w - ∫ η in dK, S_B z η * g η ∂σ_K`;
- Automatic `L²(∂K)` evaluation bound: `∫ η in dK, ‖g η‖² ∂σ_K ≤ 1 / (A * (1 - ‖w‖²)ⁿ)`;
- Uniform fixed-pole bound across `B`:
  `∀ z, ‖z‖ < 1 → ‖g z‖ ≤ 1 / (A * (1 - ‖w‖)ⁿ) + √((σ_K dK).toReal) / (A * (1 - R)ⁿ * √(A * (1 - ‖w‖²)ⁿ))`. -/
theorem ball_cavity_szego_bound {n : ℕ} (_hn : 2 ≤ n) {A R : ℝ}
    (hA : 0 < A) (hR : R < 1)
    {σ_B σ_K : Measure (EuclideanSpace ℂ (Fin n))}
    {dK : Set (EuclideanSpace ℂ (Fin n))}
    (hdK_meas : MeasurableSet dK) (hdK_fin : σ_K dK ≠ ⊤)
    (hdK_sub : ∀ η ∈ dK, ‖η‖ ≤ R)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < 1)
    {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg_int_B : Integrable (fun η => ‖g η‖ ^ 2) σ_B)
    (hSB_int_B : Integrable (fun η => ‖ballSzegoKernel A η w‖ ^ 2) σ_B)
    (hpair_int_B : Integrable (fun η => g η * conj (ballSzegoKernel A η w)) σ_B)
    (hg_int_K1 : IntegrableOn (fun η => ‖g η‖) dK σ_K)
    (hg_int_K2 : IntegrableOn (fun η => ‖g η‖ ^ 2) dK σ_K)
    (hprod_int_K : ∀ z, ‖z‖ < 1 → IntegrableOn (fun η => ballSzegoKernel A z η * g η) dK σ_K)
    (hrep_B : ∀ z, ‖z‖ < 1 → (∫ η, g η * conj (ballSzegoKernel A η z) ∂σ_B) = g z)
    (hSB_self : (∫ η, ‖ballSzegoKernel A η w‖ ^ 2 ∂σ_B) = (ballSzegoKernel A w w).re)
    (hrep_cav : ∀ z, ‖z‖ < 1 →
      (∫ η, ballSzegoKernel A η z * conj (g η) ∂σ_B) +
        (∫ η in dK, ballSzegoKernel A η z * conj (g η) ∂σ_K) =
      ballSzegoKernel A w z)
    (hg_self : (∫ η, ‖g η‖ ^ 2 ∂σ_B) + (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) = (g w).re) :
    (∀ z, ‖z‖ < 1 →
      g z = ballSzegoKernel A z w - ∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K) ∧
    (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) ≤ 1 / (A * (1 - ‖w‖ ^ 2) ^ n) ∧
    (∀ z, ‖z‖ < 1 →
      ‖g z‖ ≤ 1 / (A * (1 - ‖w‖) ^ n) +
        Real.sqrt ((σ_K dK).toReal) /
          (A * (1 - R) ^ n * Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n))) := by
  -- 1. Cavity kernel identity
  have hid : ∀ z, ‖z‖ < 1 →
      g z = ballSzegoKernel A z w - ∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K := by
    intro z hz
    have hcav := congr_arg conj (hrep_cav z hz)
    rw [map_add, ← integral_conj, ← integral_conj, ballSzegoKernel_conj_symm A w z] at hcav
    have hB_eq : (∫ η, conj (ballSzegoKernel A η z * conj (g η)) ∂σ_B) = g z := by
      have hfn : (fun η => conj (ballSzegoKernel A η z * conj (g η))) =
          fun η => g η * conj (ballSzegoKernel A η z) := by
        ext η; simp [mul_comm]
      rw [hfn, hrep_B z hz]
    have hK_eq : (∫ η in dK, conj (ballSzegoKernel A η z * conj (g η)) ∂σ_K) =
        ∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K := by
      congr 1; ext η
      simp [ballSzegoKernel_conj_symm A η z]
    rw [hB_eq, hK_eq] at hcav
    linear_combination hcav
  -- 2. Automatic L²(∂K) evaluation bound via 0 ≤ ∫ ‖g η - S_B η w‖² ∂σ_B
  have hL2_K : (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) ≤ 1 / (A * (1 - ‖w‖ ^ 2) ^ n) := by
    have hre_int : Integrable (fun η => 2 * (g η * conj (ballSzegoKernel A η w)).re) σ_B :=
      (Complex.reCLM.integrable_comp hpair_int_B).const_mul 2
    have hexp : ∀ η, ‖g η - ballSzegoKernel A η w‖ ^ 2 =
        ‖g η‖ ^ 2 - 2 * (g η * conj (ballSzegoKernel A η w)).re + ‖ballSzegoKernel A η w‖ ^ 2 := by
      intro η
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    have hnn_diff : 0 ≤ ∫ η, ‖g η - ballSzegoKernel A η w‖ ^ 2 ∂σ_B :=
      integral_nonneg (fun _ => sq_nonneg _)
    simp_rw [hexp] at hnn_diff
    have hdiff_int : Integrable (fun η => ‖g η‖ ^ 2 - 2 * (g η * conj (ballSzegoKernel A η w)).re) σ_B :=
      hg_int_B.sub hre_int
    rw [integral_add hdiff_int hSB_int_B,
        integral_sub hg_int_B hre_int,
        MeasureTheory.integral_const_mul] at hnn_diff
    have hre_eval : (∫ η, (g η * conj (ballSzegoKernel A η w)).re ∂σ_B) = (g w).re := by
      have hc := Complex.reCLM.integral_comp_comm hpair_int_B
      change (∫ η, (g η * conj (ballSzegoKernel A η w)).re ∂σ_B) =
        (∫ η, g η * conj (ballSzegoKernel A η w) ∂σ_B).re at hc
      rw [hc, hrep_B w hw]
    rw [hre_eval, hSB_self, ← hg_self] at hnn_diff
    have hB_nn : 0 ≤ ∫ η, ‖g η‖ ^ 2 ∂σ_B := integral_nonneg (fun _ => sq_nonneg _)
    have hK_nn : 0 ≤ ∫ η in dK, ‖g η‖ ^ 2 ∂σ_K := integral_nonneg (fun _ => sq_nonneg _)
    have hdiag_re : (ballSzegoKernel A w w).re = 1 / (A * (1 - ‖w‖ ^ 2) ^ n) := by
      rw [ballSzegoKernel_diag w, Complex.ofReal_re, one_div]
    rw [hdiag_re] at hnn_diff
    linarith
  -- 3. Uniform upper bound via ballSzegoKernel_upper_bound + Cauchy–Schwarz on dK
  refine ⟨hid, hL2_K, fun z hz => ?_⟩
  rw [hid z hz]
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hterm1 : ‖ballSzegoKernel A z w‖ ≤ 1 / (A * (1 - ‖w‖) ^ n) :=
    ballSzegoKernel_upper_bound hA hz.le le_rfl hw
  set M_B := 1 / (A * (1 - R) ^ n)
  have hM_B_pos : 0 < M_B := by positivity
  have hint_norm_le : ‖∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖ ≤
      M_B * ∫ η in dK, ‖g η‖ ∂σ_K := by
    calc ‖∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖
      _ ≤ ∫ η in dK, ‖ballSzegoKernel A z η * g η‖ ∂σ_K := norm_integral_le_integral_norm _
      _ ≤ ∫ η in dK, M_B * ‖g η‖ ∂σ_K := by
        apply setIntegral_mono_on (hprod_int_K z hz).norm (hg_int_K1.const_mul M_B) hdK_meas
        intro η hη
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (ballSzegoKernel_upper_bound hA hz.le (hdK_sub η hη) hR) (norm_nonneg (g η))
      _ = M_B * ∫ η in dK, ‖g η‖ ∂σ_K := MeasureTheory.integral_const_mul M_B _
  have hcs := setIntegral_le_sqrt_measure_mul_sqrt_sq hdK_meas hdK_fin
    (fun η _ => norm_nonneg (g η)) hg_int_K1 hg_int_K2
  have hsqrt_le : Real.sqrt (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K) ≤
      1 / Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n) := by
    calc Real.sqrt (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K)
      _ ≤ Real.sqrt (1 / (A * (1 - ‖w‖ ^ 2) ^ n)) := Real.sqrt_le_sqrt hL2_K
      _ = Real.sqrt 1 / Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n) := Real.sqrt_div zero_le_one _
      _ = 1 / Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n) := by rw [Real.sqrt_one]
  have hterm2 : ‖∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖ ≤
      Real.sqrt ((σ_K dK).toReal) /
        (A * (1 - R) ^ n * Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n)) := by
    calc ‖∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖
      _ ≤ M_B * (Real.sqrt ((σ_K dK).toReal) * Real.sqrt (∫ η in dK, ‖g η‖ ^ 2 ∂σ_K)) :=
        le_trans hint_norm_le (mul_le_mul_of_nonneg_left hcs hM_B_pos.le)
      _ ≤ M_B * (Real.sqrt ((σ_K dK).toReal) * (1 / Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n))) := by
        gcongr
      _ = Real.sqrt ((σ_K dK).toReal) /
            (A * (1 - R) ^ n * Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n)) := by
        simp only [M_B]
        field_simp [hA.ne', (pow_pos h1R n).ne', (Real.sqrt_pos.mpr (mul_pos hA (pow_pos h1w2 n))).ne']
  calc ‖ballSzegoKernel A z w - ∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖
    _ ≤ ‖ballSzegoKernel A z w‖ + ‖∫ η in dK, ballSzegoKernel A z η * g η ∂σ_K‖ :=
      norm_sub_le _ _
    _ ≤ 1 / (A * (1 - ‖w‖) ^ n) +
        Real.sqrt ((σ_K dK).toReal) /
          (A * (1 - R) ^ n * Real.sqrt (A * (1 - ‖w‖ ^ 2) ^ n)) :=
      add_le_add hterm1 hterm2

/-! ## 2. Circular-Domain Homogeneous Mode Summability & Uniform Continuity -/

/-- Unconditional summability of `∑_{j=0}^∞ (1 + j)ⁿ / t^j` for every `n : ℕ` and `t > 1`. -/
theorem summable_one_add_pow_div_pow (n : ℕ) {t : ℝ} (ht : 1 < t) :
    Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ n) / t ^ j) := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have hr_norm : ‖t⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
    exact inv_lt_one_of_one_lt₀ ht
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one n hr_norm
  have hshift := hgeom.comp_injective Nat.succ_injective
  have hmul := hshift.mul_left t
  refine hmul.congr fun j => ?_
  simp only [Function.comp_apply, Nat.cast_succ, pow_succ, inv_pow]
  field_simp [ht_pos.ne']
  ring

/-- **Circular-Domain Homogeneous Mode Convergence (Theorem 1.5(b)):**
If the homogeneous mode kernels `K_mode j : α → α → ℂ` satisfy:
1. Pole scaling `K_mode j z w = ((t : ℂ) ^ j)⁻¹ * K_mode j z w_scaled` on `closure D`,
2. Polynomial Markov–Bernstein + Bessel bound `‖K_mode j z w_scaled‖ ≤ C_D * (1 + j)ⁿ * M_tw`
   (`C_D ≥ 0, M_tw ≥ 0`) on `closure D`,
3. Continuity `ContinuousOn (fun z => K_mode j z w) (closure D)` for every `j : ℕ`, and
4. Interior kernel series expansion `HasSum (fun j => K_mode j z w) (S_D z w)` for `z ∈ D`,
then the mode series converges uniformly on `closure D` to a continuous extension `S_ext` of
`S_D(·, w)`, and `∀ z ∈ D, ‖S_D z w‖ ≤ C_D * M_tw * ∑' j : ℕ, ((1 + j) ^ n) / t ^ j`. -/
theorem circular_domain_mode_bound {α : Type*} [TopologicalSpace α] {D : Set α}
    (n : ℕ) {t C_D M_tw : ℝ} (ht : 1 < t) (_hCD : 0 ≤ C_D) (_hM : 0 ≤ M_tw)
    {w w_scaled : α} {K_mode : ℕ → α → α → ℂ} {S_D : α → α → ℂ}
    (hscale : ∀ (j : ℕ), ∀ z ∈ closure D,
      K_mode j z w = (((t : ℂ) ^ j)⁻¹) * K_mode j z w_scaled)
    (hpoly : ∀ (j : ℕ), ∀ z ∈ closure D,
      ‖K_mode j z w_scaled‖ ≤ C_D * ((1 + (j : ℝ)) ^ n) * M_tw)
    (hcont : ∀ j : ℕ, ContinuousOn (fun z => K_mode j z w) (closure D))
    (hsum : ∀ z ∈ D, HasSum (fun j : ℕ => K_mode j z w) (S_D z w)) :
    let S_ext : α → ℂ := fun z => ∑' j : ℕ, K_mode j z w
    ContinuousOn S_ext (closure D) ∧
    (∀ z ∈ D, S_ext z = S_D z w) ∧
    (∀ z ∈ closure D,
      ‖S_ext z‖ ≤ C_D * M_tw * ∑' j : ℕ, ((1 + (j : ℝ)) ^ n) / t ^ j) ∧
    (∀ z ∈ D,
      ‖S_D z w‖ ≤ C_D * M_tw * ∑' j : ℕ, ((1 + (j : ℝ)) ^ n) / t ^ j) := by
  dsimp only
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  let u : ℕ → ℝ := fun j => C_D * M_tw * (((1 + (j : ℝ)) ^ n) / t ^ j)
  have hu_sum : Summable u := (summable_one_add_pow_div_pow n ht).mul_left (C_D * M_tw)
  have hterm_le : ∀ (j : ℕ) (z : α), z ∈ closure D → ‖K_mode j z w‖ ≤ u j := by
    intro j z hz
    rw [hscale j z hz, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht_pos]
    calc (t ^ j)⁻¹ * ‖K_mode j z w_scaled‖
      _ ≤ (t ^ j)⁻¹ * (C_D * ((1 + (j : ℝ)) ^ n) * M_tw) :=
        mul_le_mul_of_nonneg_left (hpoly j z hz) (inv_nonneg.mpr (pow_nonneg ht_pos.le j))
      _ = u j := by simp only [u]; ring
  have hcont_ext : ContinuousOn (fun z => ∑' j : ℕ, K_mode j z w) (closure D) :=
    continuousOn_tsum hcont hu_sum hterm_le
  have heq_D : ∀ z ∈ D, (∑' j : ℕ, K_mode j z w) = S_D z w :=
    fun z hz => (hsum z hz).tsum_eq
  have hbd_cl : ∀ z ∈ closure D,
      ‖∑' j : ℕ, K_mode j z w‖ ≤ C_D * M_tw * ∑' j : ℕ, ((1 + (j : ℝ)) ^ n) / t ^ j := by
    intro z hz
    have hnorm_sum : Summable (fun j : ℕ => ‖K_mode j z w‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hterm_le j z hz) hu_sum
    calc ‖∑' j : ℕ, K_mode j z w‖
      _ ≤ ∑' j : ℕ, ‖K_mode j z w‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : ℕ, u j := hnorm_sum.tsum_le_tsum (fun j => hterm_le j z hz) hu_sum
      _ = C_D * M_tw * ∑' j : ℕ, ((1 + (j : ℝ)) ^ n) / t ^ j := by
        simp only [u, tsum_mul_left]
  refine ⟨hcont_ext, heq_D, hbd_cl, fun z hz => ?_⟩
  rw [← heq_D z hz]
  exact hbd_cl z (subset_closure hz)

/-! ## 3. Topological-Boundary Bidisc Fixed-Pole Bound -/

/-- Four-term topological-boundary bidisc Szegő integrand (cf. P. M. Knopf, *Indiana Univ. Math. J.*
**38** (1989), no. 1, Lemma 3.2(a), p. 61). -/
def bidiscSzegoIntegrand (x y : ℂ) (s : ℝ) : ℂ :=
  let sc : ℂ := (s : ℂ)
  (x * y * sc ^ 3) / ((1 - x * sc) ^ 2 * (1 - y * sc) ^ 2) +
  (x * sc ^ 2) / ((1 - x * sc) ^ 2 * (1 - y * sc)) +
  (y * sc ^ 2) / ((1 - x * sc) * (1 - y * sc) ^ 2) +
  sc / ((1 - x * sc) * (1 - y * sc))

/-- Integral formula for the topological-boundary bidisc Szegő kernel. -/
def bidiscSzegoKernel (x y : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) ^ 2)) * ∫ s in (0 : ℝ)..1, bidiscSzegoIntegrand x y s

theorem bidisc_topological_integrand_compact {x y : ℂ} {s : ℝ}
    (hx : 1 - x * (s : ℂ) ≠ 0) (hy : 1 - y * (s : ℂ) ≠ 0) :
    bidiscSzegoIntegrand x y s =
      (s : ℂ) / ((1 - x * (s : ℂ)) ^ 2 * (1 - y * (s : ℂ)) ^ 2) := by
  unfold bidiscSzegoIntegrand
  dsimp only
  field_simp [hx, hy]
  ring

theorem bidisc_topological_fixed_pole_bound {z₁ z₂ w₁ w₂ : ℂ}
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (hw₁ : ‖w₁‖ < 1) (hw₂ : ‖w₂‖ < 1) :
    ‖bidiscSzegoKernel (z₁ * conj w₁) (z₂ * conj w₂)‖ ≤
      1 / (4 * Real.pi ^ 2 * (1 - ‖w₁‖) ^ 2 * (1 - ‖w₂‖) ^ 2) := by
  let D := (1 - ‖w₁‖) ^ 2 * (1 - ‖w₂‖) ^ 2
  have hD : 0 < D := mul_pos (pow_pos (sub_pos.mpr hw₁) 2) (pow_pos (sub_pos.mpr hw₂) 2)
  have hd : ∀ {z w : ℂ}, ‖z‖ ≤ 1 → ∀ {s : ℝ}, s ∈ Ioc (0 : ℝ) 1 →
      1 - ‖w‖ ≤ ‖(1 : ℂ) - (z * conj w) * (s : ℂ)‖ := by
    intro z w hz s hs
    apply one_sub_le_norm_one_sub
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    calc ‖z‖ * ‖w‖ * s ≤ ‖z‖ * ‖w‖ * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (norm_nonneg z) (norm_nonneg w))
      _ = ‖z‖ * ‖w‖ := mul_one _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hint : ‖∫ s in (0 : ℝ)..1, bidiscSzegoIntegrand (z₁ * conj w₁) (z₂ * conj w₂) s‖ ≤
      ∫ s in (0 : ℝ)..1, s / D := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((continuous_id.div_const D).intervalIntegrable 0 1)
    filter_upwards with s hs
    have h₁ := hd (z := z₁) (w := w₁) hz₁ hs
    have h₂ := hd (z := z₂) (w := w₂) hz₂ hs
    have hne1 : 1 - (z₁ * conj w₁) * (s : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hw₁) h₁)
    have hne2 : 1 - (z₂ * conj w₂) * (s : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hw₂) h₂)
    rw [bidisc_topological_integrand_compact hne1 hne2,
        norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs.1]
    apply div_le_div_of_nonneg_left hs.1.le hD
    dsimp [D]
    gcongr
  have hint_eval : (∫ s in (0 : ℝ)..1, s / D) = 1 / (2 * D) := by
    rw [intervalIntegral.integral_div]
    have hid_int : (∫ s in (0 : ℝ)..1, s) = 1 / 2 := by
      have hftc : (∫ s in (0 : ℝ)..1, s) = (1 : ℝ) ^ 2 / 2 - 0 ^ 2 / 2 := by
        apply integral_eq_sub_of_hasDerivAt (f := fun s => s ^ 2 / 2)
        · intro s _
          convert ((hasDerivAt_id' s).fun_pow 2).div_const 2 using 1; ring
        · exact continuous_id.intervalIntegrable 0 1
      linarith
    rw [hid_int]
    field_simp [hD.ne']
  rw [hint_eval] at hint
  unfold bidiscSzegoKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_mul, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  calc 1 / (2 * Real.pi ^ 2) *
        ‖∫ s in (0 : ℝ)..1, bidiscSzegoIntegrand (z₁ * conj w₁) (z₂ * conj w₂) s‖
    _ ≤ 1 / (2 * Real.pi ^ 2) * (1 / (2 * D)) := by gcongr
    _ = 1 / (4 * Real.pi ^ 2 * (1 - ‖w₁‖) ^ 2 * (1 - ‖w₂‖) ^ 2) := by
      dsimp [D]
      field_simp [hpi.ne', (sub_pos.mpr hw₁).ne', (sub_pos.mpr hw₂).ne']
      ring

end SzegoFixedPoleSmooth
