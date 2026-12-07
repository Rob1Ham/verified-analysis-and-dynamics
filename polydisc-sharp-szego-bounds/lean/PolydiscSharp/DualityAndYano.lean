import PolydiscSharp.ConeLowerBounds
import TheoremTwoTwo
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Self-Adjoint `L^p / L^{p'}` Duality and Explicit Finite-Measure Yano Extrapolation

This module establishes two general functional-analytic theorems on finite measure spaces `(X, μ)`
and specializes them unconditionally to the topological-boundary Szegő projections on `∂𝔻^2` and `∂𝔻^n`:

1. **Self-Adjoint `L^p / L^{p'}` Duality (`orthogonal_extension_norm_symm`):**
   For any finite measure `μ`, closed subspace `H ≤ L^2(μ)`, and conjugate exponents `1 < p < ∞`,
   `q = p / (p - 1)`, bounded extensions `T_p` on `L^p(μ)` and `T_q` on `L^q(μ)` agreeing with
   `H.starProjection` on `L^r ∩ L^2` satisfy `‖T_p‖ = ‖T_q‖`.
   - Unconditional consequence on `∂𝔻^2`: `‖P_s‖_{L^p} = ‖P_s‖_{L^{p'}}` for all `1 < p < ∞`, and
     `1 / (18432 e^3) * (p - 1)^2 ≤ ‖P_s‖_{L^p(∂𝔻^2)} ≤ 16384 p^2` for all `2 ≤ p < ∞`.
   - Unconditional consequence on `∂𝔻^n` (`n ≥ 2`): `‖P_s‖_{L^p} = ‖P_s‖_{L^{p'}}` for all
     `1 < p < ∞`, and `polydiscLowerConst n * (p - 1)^n ≤ ‖P_s‖_{L^p(∂𝔻^n)}` for all `2 ≤ p < ∞`.

2. **Explicit Finite-Measure Yano Extrapolation (`yano_power_ineq`, `yano_extrapolation`):**
   - Elementary power inequality `u^{(m+1)/(m+2)} ≤ 2 u + 2^{-m/2}` for all `u ≥ 0` and `m ≥ 1`.
   - For any finite measure `μ`, `n ≥ 1`, and `L^2(μ)` contraction `P` satisfying
     `‖P g‖_{L^p(μ)} ≤ C_0 (p - 1)^{-n} ‖g‖_{L^p(μ)}` across `1 < p ≤ 2` on bounded measurable `g`,
     `P` extends uniquely from `L^2(μ)` to `L(log⁺ L)^n(μ) → L^1(μ)` with explicit modular bound
     `‖P_1 f‖_{L^1(μ)} ≤ K_0 + K_1 ∫ ‖f‖ (log⁺ ‖f‖)^n dμ` and homogeneous Luxemburg norm bound
     `‖P_1 f‖_{L^1(μ)} ≤ (K_0 + K_1) ‖f‖_{L(1 + log⁺ L)^n(μ)}`.
   - Unconditional consequence on `∂𝔻^2` (cf. Knopf 1989, Corollary 3.4): modular and Luxemburg
     `L(log⁺ L)^2(∂𝔻^2) → L^1(∂𝔻^2)` boundedness of the bidisc Szegő projection.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators

namespace PolydiscSharp
open PolydiscMoments SzegoSection CauchyLp

/-! ## 1. Self-Adjoint `L^p / L^{p'}` Duality on Finite Measure Spaces -/

/-- Dual norming map `z ↦ (z / ‖z‖) ‖z‖^{p - 1}` (`0` at `0`) for `p > 1`. -/
def dualSign (p : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (z / (‖z‖ : ℂ)) * ((‖z‖ ^ (p - 1) : ℝ) : ℂ)

theorem measurable_dualSign (p : ℝ) : Measurable (dualSign p) := by
  unfold dualSign
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_norm)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const (p - 1))))

theorem norm_dualSign {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖dualSign p z‖ = ‖z‖ ^ (p - 1) := by
  unfold dualSign
  split_ifs with hz
  · rw [hz, norm_zero, Real.zero_rpow (by linarith)]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self hnz, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]

theorem mul_conj_dualSign {p : ℝ} (hp : 1 < p) (z : ℂ) :
    z * conj (dualSign p z) = ((‖z‖ ^ p : ℝ) : ℂ) := by
  unfold dualSign
  split_ifs with hz
  · rw [hz, zero_mul, norm_zero, Real.zero_rpow (by linarith), Complex.ofReal_zero]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
    rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc z * (conj z / (‖z‖ : ℂ) * ((‖z‖ ^ (p - 1) : ℝ) : ℂ))
        = ((z * conj z) / (‖z‖ : ℂ)) * ((‖z‖ ^ (p - 1) : ℝ) : ℂ) := by ring
      _ = ((‖z‖ : ℂ) * ((‖z‖ ^ (p - 1) : ℝ) : ℂ)) := by
          rw [hzz]
          congr 1
          field_simp [hnz_c]
          push_cast
          ring
      _ = ((‖z‖ ^ p : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          conv_rhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_one]

private theorem trunc_tendsto_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (x : Lp ℂ (ENNReal.ofReal p) μ) :
    let mset : ℕ → Set X := fun m => {z : X | ‖x z‖ ≤ (m : ℝ)}
    have hm : ∀ m, NullMeasurableSet (mset m) μ := fun m =>
      nullMeasurableSet_le (Lp.aestronglyMeasurable x).norm.aemeasurable aemeasurable_const
    Tendsto (fun m : ℕ => ((Lp.memLp x).indicator (hm m)).toLp ((mset m).indicator x))
      atTop (𝓝 x) := by
  intro mset hm
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hx_toLp : (Lp.memLp x).toLp x = x := Lp.toLp_coeFn x (Lp.memLp x)
  suffices h : Tendsto (fun m : ℕ => ((Lp.memLp x).indicator (hm m)).toLp ((mset m).indicator x))
      atTop (𝓝 ((Lp.memLp x).toLp x)) by
    rwa [hx_toLp] at h
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun m => (mset m).indicator (x : X → ℂ))
    (fun m => (Lp.memLp x).indicator (hm m)) (x : X → ℂ) (Lp.memLp x)]
  let F : ℕ → X → ℝ := fun m z => ‖(mset m).indicator (x : X → ℂ) z - x z‖ ^ p
  have hdom : Integrable (fun z : X => ‖x z‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using (Lp.memLp x).integrable_norm_rpow hne0 htop
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) μ := fun m =>
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
      ((((Lp.aestronglyMeasurable x).indicator₀ (hm m)).sub (Lp.aestronglyMeasurable x)).norm)
  have hF_bd : ∀ m : ℕ, ∀ᵐ z ∂μ, ‖F m z‖ ≤ ‖x z‖ ^ p := fun m =>
    Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs]
      dsimp only [F]
      by_cases h : z ∈ mset m
      · rw [Set.indicator_of_mem h, sub_self, norm_zero, Real.zero_rpow hp0.ne', abs_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
      · rw [Set.indicator_of_notMem h, zero_sub, norm_neg,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have hF_lim : ∀ᵐ z ∂μ, Tendsto (fun m : ℕ => F m z) atTop (𝓝 0) :=
    Eventually.of_forall (fun z => by
      refine Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop ⌈‖x z‖⌉₊] with m hm_ge
      have hz_mem : z ∈ mset m := (Nat.le_ceil ‖x z‖).trans (by exact_mod_cast hm_ge)
      dsimp only [F]
      rw [Set.indicator_of_mem hz_mem, sub_self, norm_zero, Real.zero_rpow hp0.ne'])
  have hlim_int := tendsto_integral_of_dominated_convergence _ hF_meas hdom hF_bd hF_lim
  have hlim0 : Tendsto (fun m : ℕ => ∫ z, F m z ∂μ) atTop (𝓝 0) := by simpa using hlim_int
  have hlim_rpow : Tendsto (fun m : ℕ => (∫ z, F m z ∂μ) ^ p⁻¹) atTop (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (inv_nonneg.mpr hp0.le)).continuousAt.tendsto.comp hlim0
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using hc
  have hlim_enn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_rpow
  have heq_norm : ∀ m : ℕ,
      eLpNorm ((mset m).indicator (x : X → ℂ) - (x : X → ℂ)) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ z, F m z ∂μ) ^ p⁻¹) := by
    intro m
    rw [(((Lp.memLp x).indicator (hm m)).sub (Lp.memLp x)).eLpNorm_eq_integral_rpow_norm hne0 htop,
      ENNReal.toReal_ofReal hp0.le]
    rfl
  simp_rw [heq_norm]
  simpa [Function.comp_def] using hlim_enn

/-- One-sided duality inequality `‖T_p‖ ≤ ‖T_q‖` for extensions of a Hilbert orthogonal projection. -/
theorem orthogonal_extension_norm_le_dual {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (H : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace H]
    {p q : ℝ} (hp : 1 < p) (hq_conj : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Tp : Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    (Tq : Lp ℂ (ENNReal.ofReal q) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ)
    (hTp : ∀ (x : Lp ℂ (ENNReal.ofReal p) μ) (y : Lp ℂ 2 μ),
      (x : X → ℂ) =ᵐ[μ] y → (Tp x : X → ℂ) =ᵐ[μ] H.starProjection y)
    (hTq : ∀ (x : Lp ℂ (ENNReal.ofReal q) μ) (y : Lp ℂ 2 μ),
      (x : X → ℂ) =ᵐ[μ] y → (Tq x : X → ℂ) =ᵐ[μ] H.starProjection y) :
    ‖Tp‖ ≤ ‖Tq‖ := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := (Real.holderConjugate_iff.mp hq_conj.symm).1
  have hq0 : 0 < q := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Tq)
  intro x
  -- Suffices to check on height truncations `x_m` via `trunc_tendsto_Lp`
  let mset : ℕ → Set X := fun m => {z : X | ‖x z‖ ≤ (m : ℝ)}
  have hm_null : ∀ m : ℕ, NullMeasurableSet (mset m) μ := fun m =>
    nullMeasurableSet_le (Lp.aestronglyMeasurable x).norm.aemeasurable aemeasurable_const
  let xm : ℕ → Lp ℂ (ENNReal.ofReal p) μ :=
    fun m => ((Lp.memLp x).indicator (hm_null m)).toLp ((mset m).indicator x)
  have hxm_lim : Tendsto xm atTop (𝓝 x) := trunc_tendsto_Lp hp.le x
  have hnorm_lhs : Tendsto (fun m : ℕ => ‖Tp (xm m)‖) atTop (𝓝 ‖Tp x‖) :=
    (continuous_norm.comp Tp.continuous).tendsto x |>.comp hxm_lim
  have hnorm_rhs : Tendsto (fun m : ℕ => ‖Tq‖ * ‖xm m‖) atTop (𝓝 (‖Tq‖ * ‖x‖)) :=
    (continuous_const.mul continuous_norm).tendsto x |>.comp hxm_lim
  refine le_of_tendsto_of_tendsto hnorm_lhs hnorm_rhs (Eventually.of_forall (fun m => ?_))
  dsimp only
  -- Fix `m : ℕ`: `(mset m).indicator x` is bounded by `m`, hence in `L^2(μ)`
  have hxm_mem2 : MemLp ((mset m).indicator x) 2 μ :=
    MemLp.of_bound ((Lp.aestronglyMeasurable x).indicator₀ (hm_null m)) (m : ℝ)
      (Eventually.of_forall (fun z => by
        by_cases hz : z ∈ mset m
        · rw [Set.indicator_of_mem hz]; exact hz
        · simp [hz]))
  let ym : Lp ℂ 2 μ := hxm_mem2.toLp ((mset m).indicator x)
  have hxy : (xm m : X → ℂ) =ᵐ[μ] ym :=
    (((Lp.memLp x).indicator (hm_null m)).coeFn_toLp).trans hxm_mem2.coeFn_toLp.symm
  let G : Lp ℂ 2 μ := H.starProjection ym
  have hTp_ae : (Tp (xm m) : X → ℂ) =ᵐ[μ] G := hTp (xm m) ym hxy
  have hG_memp : MemLp G (ENNReal.ofReal p) μ :=
    (Lp.memLp (Tp (xm m))).ae_eq hTp_ae
  have hTp_norm_p : ‖Tp (xm m)‖ ^ p = ∫ z : X, ‖G z‖ ^ p ∂μ := by
    have hn : ‖Tp (xm m)‖ = (∫ z : X, ‖G z‖ ^ p ∂μ) ^ p⁻¹ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hTp_ae,
        hG_memp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal
          (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)]
    rw [hn, Real.rpow_inv_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hp0.ne']
  -- Truncate the dual test of `G` at height `k : ℕ`
  let kset : ℕ → Set X := fun k => {z : X | ‖G z‖ ≤ (k : ℝ)}
  have hk_null : ∀ k : ℕ, NullMeasurableSet (kset k) μ := fun k =>
    nullMeasurableSet_le (Lp.aestronglyMeasurable G).norm.aemeasurable aemeasurable_const
  let hk_fn : ℕ → X → ℂ := fun k => (kset k).indicator (fun z => dualSign p (G z))
  have h_each_k : ∀ k : ℕ,
      (∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ) ≤
        ‖Tq‖ * ‖xm m‖ * ‖Tp (xm m)‖ ^ (p - 1) := by
    intro k
    have hmeas_hk : AEStronglyMeasurable (hk_fn k) μ :=
      (((measurable_dualSign p).comp_aemeasurable
        (Lp.aestronglyMeasurable G).aemeasurable).aestronglyMeasurable).indicator₀ (hk_null k)
    have hbd_hk : ∀ z : X, ‖hk_fn k z‖ ≤ (k : ℝ) ^ (p - 1) := by
      intro z
      dsimp [hk_fn]
      by_cases hz : z ∈ kset k
      · rw [Set.indicator_of_mem hz, norm_dualSign hp]
        exact Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hmem_q : MemLp (hk_fn k) (ENNReal.ofReal q) μ :=
      MemLp.of_bound hmeas_hk ((k : ℝ) ^ (p - 1)) (Eventually.of_forall hbd_hk)
    have hmem_2 : MemLp (hk_fn k) 2 μ :=
      MemLp.of_bound hmeas_hk ((k : ℝ) ^ (p - 1)) (Eventually.of_forall hbd_hk)
    let uq : Lp ℂ (ENNReal.ofReal q) μ := hmem_q.toLp (hk_fn k)
    let u2 : Lp ℂ 2 μ := hmem_2.toLp (hk_fn k)
    have hu_ae : (uq : X → ℂ) =ᵐ[μ] u2 := hmem_q.coeFn_toLp.trans hmem_2.coeFn_toLp.symm
    have hTq_ae : (Tq uq : X → ℂ) =ᵐ[μ] H.starProjection u2 := hTq uq u2 hu_ae
    -- Self-adjointness of `H.starProjection` in `L^2(μ)`
    have hadj : ⟪u2, H.starProjection ym⟫_ℂ = ⟪H.starProjection u2, ym⟫_ℂ :=
      (Submodule.inner_starProjection_left_eq_right H u2 ym).symm
    have hlhs_inner : ⟪u2, H.starProjection ym⟫_ℂ =
        ((∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun z : X => ⟪u2 z, G z⟫_ℂ) =ᵐ[μ]
          (fun z : X => (((kset k).indicator (fun w => ‖G w‖ ^ p) z : ℝ) : ℂ)) := by
        filter_upwards [hmem_2.coeFn_toLp] with z hz
        rw [RCLike.inner_apply, hz]
        dsimp [hk_fn]
        by_cases hzk : z ∈ kset k
        · rw [Set.indicator_of_mem hzk, Set.indicator_of_mem hzk, mul_conj_dualSign hp]
        · rw [Set.indicator_of_notMem hzk, Set.indicator_of_notMem hzk, map_zero, mul_zero,
            Complex.ofReal_zero]
      exact (integral_congr_ae hcongr).trans (integral_complex_ofReal)
    have hrhs_inner : ⟪H.starProjection u2, ym⟫_ℂ =
        ∫ z : X, xm m z * conj (Tq uq z) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hTq_ae, hxy] with z h1 h2
      rw [RCLike.inner_apply, ← h1, ← h2]
    have hint_eq : ((∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ : ℝ) : ℂ) =
        ∫ z : X, xm m z * conj (Tq uq z) ∂μ :=
      hlhs_inner.symm.trans (hadj.trans hrhs_inner)
    have hnn_int : 0 ≤ ∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ :=
      integral_nonneg (fun z => by
        by_cases hz : z ∈ kset k <;> simp [hz, Real.rpow_nonneg (norm_nonneg _)])
    have hnorm_int : (∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ) ≤
        ∫ z : X, ‖xm m z‖ * ‖Tq uq z‖ ∂μ := by
      have h1 := congrArg norm hint_eq
      rw [Complex.norm_real, Real.norm_of_nonneg hnn_int] at h1
      rw [h1]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Eventually.of_forall (fun z => by dsimp only; rw [norm_mul, norm_conj]))))
    have hholder : (∫ z : X, ‖xm m z‖ * ‖Tq uq z‖ ∂μ) ≤ ‖xm m‖ * ‖Tq uq‖ := by
      have hh := integral_mul_norm_le_Lp_mul_Lq hq_conj (Lp.memLp (xm m)) (Lp.memLp (Tq uq))
      have hnx : ‖xm m‖ = (∫ z : X, ‖xm m z‖ ^ p ∂μ) ^ (1 / p) := by
        rw [Lp.norm_def,
          (Lp.memLp (xm m)).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le, one_div,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)]
      have hnu : ‖Tq uq‖ = (∫ z : X, ‖Tq uq z‖ ^ q ∂μ) ^ (1 / q) := by
        rw [Lp.norm_def,
          (Lp.memLp (Tq uq)).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hq0.le, one_div,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)]
      rwa [← hnx, ← hnu] at hh
    have huq_norm : ‖uq‖ ≤ ‖Tp (xm m)‖ ^ (p - 1) := by
      have hnu : ‖uq‖ = (∫ z : X, ‖hk_fn k z‖ ^ q ∂μ) ^ q⁻¹ := by
        rw [Lp.norm_toLp,
          hmem_q.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hq0.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)]
      have hpq : (p - 1) * q = p := by
        rw [← hq_conj.div_conj_eq_sub_one]
        field_simp [hq0.ne']
      have hpq_inv : p⁻¹ * (p - 1) = q⁻¹ := by
        rw [← hq_conj.div_conj_eq_sub_one]
        field_simp [hp0.ne', hq0.ne']
      have hdom_G : Integrable (fun z : X => ‖G z‖ ^ p) μ := by
        simpa [ENNReal.toReal_ofReal hp0.le] using
          hG_memp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have hint_hk : Integrable (fun z : X => ‖hk_fn k z‖ ^ q) μ := by
        simpa [ENNReal.toReal_ofReal hq0.le] using
          hmem_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      have hpnt_q : ∀ z : X, ‖hk_fn k z‖ ^ q ≤ ‖G z‖ ^ p := by
        intro z
        dsimp [hk_fn]
        by_cases hz : z ∈ kset k
        · rw [Set.indicator_of_mem hz, norm_dualSign hp, ← Real.rpow_mul (norm_nonneg _), hpq]
        · rw [Set.indicator_of_notMem hz, norm_zero, Real.zero_rpow hq0.ne']
          exact Real.rpow_nonneg (norm_nonneg _) _
      have hint_le := integral_mono hint_hk hdom_G hpnt_q
      rw [hnu]
      calc (∫ z : X, ‖hk_fn k z‖ ^ q ∂μ) ^ q⁻¹
          ≤ (∫ z : X, ‖G z‖ ^ p ∂μ) ^ q⁻¹ :=
            Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
              hint_le (inv_nonneg.mpr hq0.le)
        _ = (‖Tp (xm m)‖ ^ p) ^ q⁻¹ := by rw [hTp_norm_p]
        _ = ‖Tp (xm m)‖ ^ (p - 1) := by
            rw [← Real.rpow_mul (norm_nonneg _), show p * q⁻¹ = p * (p⁻¹ * (p - 1)) by rw [hpq_inv],
              ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
    calc (∫ z : X, (kset k).indicator (fun w => ‖G w‖ ^ p) z ∂μ)
        ≤ ‖xm m‖ * ‖Tq uq‖ := hnorm_int.trans hholder
      _ ≤ ‖xm m‖ * (‖Tq‖ * ‖uq‖) :=
          mul_le_mul_of_nonneg_left (Tq.le_opNorm uq) (norm_nonneg _)
      _ ≤ ‖xm m‖ * (‖Tq‖ * ‖Tp (xm m)‖ ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huq_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖Tq‖ * ‖xm m‖ * ‖Tp (xm m)‖ ^ (p - 1) := by ring
  -- Pass `k → ∞` via dominated convergence on `‖G‖^p`
  have hG_int : Integrable (fun z : X => ‖G z‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hG_memp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hk_tend := tendsto_integral_of_dominated_convergence
    (F := fun k z => (kset k).indicator (fun w => ‖G w‖ ^ p) z)
    (bound := fun z : X => ‖G z‖ ^ p)
    (fun k => hG_int.aestronglyMeasurable.indicator₀ (hk_null k))
    hG_int
    (fun k => Eventually.of_forall (fun z => by
      by_cases hz : z ∈ kset k
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _))
    (Eventually.of_forall (fun z => by
      refine Tendsto.congr' (f₁ := fun _ : ℕ => ‖G z‖ ^ p) ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop ⌈‖G z‖⌉₊] with k hk_ge
      have hzk : z ∈ kset k := (Nat.le_ceil ‖G z‖).trans (by exact_mod_cast hk_ge)
      exact (Set.indicator_of_mem hzk (fun w => ‖G w‖ ^ p)).symm))
  have hp_le : ‖Tp (xm m)‖ ^ p ≤ ‖Tq‖ * ‖xm m‖ * ‖Tp (xm m)‖ ^ (p - 1) := by
    rw [hTp_norm_p]
    exact le_of_tendsto hk_tend (Eventually.of_forall h_each_k)
  rcases eq_or_lt_of_le (norm_nonneg (Tp (xm m))) with h0 | hpos
  · rw [← h0]; positivity
  · have hrpow_split : ∀ a : ℝ, 0 < a → a ^ p = a * a ^ (p - 1) := by
      intro a ha
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add ha, Real.rpow_one]
    rw [hrpow_split _ hpos] at hp_le
    exact le_of_mul_le_mul_right hp_le (Real.rpow_pos_of_pos hpos _)

/-- **Exact Self-Adjoint `L^p / L^{p'}` Duality (`‖T_p‖ = ‖T_q‖`):**
Symmetric form of `orthogonal_extension_norm_le_dual`. -/
theorem orthogonal_extension_norm_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (H : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace H]
    {p q : ℝ} (hp : 1 < p) (hq_conj : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Tp : Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal p) μ)
    (Tq : Lp ℂ (ENNReal.ofReal q) μ →L[ℂ] Lp ℂ (ENNReal.ofReal q) μ)
    (hTp : ∀ (x : Lp ℂ (ENNReal.ofReal p) μ) (y : Lp ℂ 2 μ),
      (x : X → ℂ) =ᵐ[μ] y → (Tp x : X → ℂ) =ᵐ[μ] H.starProjection y)
    (hTq : ∀ (x : Lp ℂ (ENNReal.ofReal q) μ) (y : Lp ℂ 2 μ),
      (x : X → ℂ) =ᵐ[μ] y → (Tq x : X → ℂ) =ᵐ[μ] H.starProjection y) :
    ‖Tp‖ = ‖Tq‖ := by
  have hq : 1 < q := (Real.holderConjugate_iff.mp hq_conj.symm).1
  exact le_antisymm
    (orthogonal_extension_norm_le_dual H hp hq_conj Tp Tq hTp hTq)
    (orthogonal_extension_norm_le_dual H hq hq_conj.symm Tq Tp hTq hTp)

/-- **Unconditional `2 ≤ p < ∞` Lower Bound on `∂𝔻^n` (`n ≥ 2`, `eq. (1.3)`):**
By `PolydiscSurface.published_theorem` (existence of `T_{p'}`) and `orthogonal_extension_norm_symm`,
every bounded `L^p(∂𝔻^n)` extension `T` (`2 ≤ p < ∞`) satisfies `polydiscLowerConst n * (p - 1)^n ≤ ‖T‖`. -/
theorem polydisc_extension_norm_lower_ge_two {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 ≤ p)
    (T : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n))
    (hT : ∀ (x : Lp ℂ (ENNReal.ofReal p) (PolydiscMoments.surface n)) (f : HardyDensity.L2 n),
      (x : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] f →
      (T x : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] (SzegoSection.hardy n).starProjection f) :
    polydiscLowerConst n * (p - 1) ^ n ≤ ‖T‖ := by
  have hp : 1 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_conj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := (Real.holderConjugate_iff.mp hq_conj.symm).1
  have hq2 : q ≤ 2 := by
    dsimp [q]
    rw [div_le_iff₀ (by linarith : 0 < p - 1)]
    linarith
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨Tq, _, _, hTq⟩ := PolydiscSurface.published_theorem n (by omega) q hq
  have hsymm := orthogonal_extension_norm_symm (SzegoSection.hardy n) hp hq_conj T Tq hT hTq
  have hlo_q := polydisc_extension_norm_lower hn q hq hq2 Tq hTq
  have hq_sub : 1 / (q - 1) ^ n = (p - 1) ^ n := by
    have h1 : q - 1 = 1 / (p - 1) := by
      dsimp [q]
      field_simp [show p - 1 ≠ 0 by linarith]
      ring
    rw [h1, one_div_pow, one_div_one_div]
  rw [hsymm]
  calc polydiscLowerConst n * (p - 1) ^ n
      = polydiscLowerConst n / (q - 1) ^ n := by rw [div_eq_mul_one_div, hq_sub]
    _ ≤ ‖Tq‖ := hlo_q

/-- **Unconditional Bidisc (`n = 2`) Sharp Two-Sided Norm Across ALL `1 < p < ∞`:**
Combines `CauchyLp.boundedSzego`, `bidisc_extension_norm_lower_all_le_two`, and self-adjoint duality. -/
theorem bidisc_szego_norm_all_exponents (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    let T := CauchyLp.boundedSzego p hp
    ‖T‖ ≤ 16384 * (max p (p / (p - 1))) ^ 2 ∧
      (p ≤ 2 → 1 / (18432 * Real.exp 3 * (p - 1) ^ 2) ≤ ‖T‖ ∧ ‖T‖ ≤ 65536 / (p - 1) ^ 2) ∧
      (2 ≤ p → (1 / (18432 * Real.exp 3)) * (p - 1) ^ 2 ≤ ‖T‖ ∧
        (1 / (73728 * Real.exp 3)) * p ^ 2 ≤ ‖T‖ ∧ ‖T‖ ≤ 16384 * p ^ 2) := by
  intro T
  have hpm : 0 < p - 1 := by linarith
  have hupper : ‖T‖ ≤ 16384 * (max p (p / (p - 1))) ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [← CauchyLp.cost_as_max hp]
    exact CauchyLp.bounded_szego_norm p hp x
  refine ⟨hupper, fun hp2 => ?_, fun hp2 => ?_⟩
  · refine ⟨bidisc_extension_norm_lower_all_le_two p hp hp2 T (CauchyLp.agrees_with_orthogonal p hp), ?_⟩
    have hmax : max p (p / (p - 1)) = p / (p - 1) :=
      max_eq_right ((le_div_iff₀ hpm).mpr (by nlinarith))
    rw [hmax] at hupper
    refine hupper.trans ?_
    rw [div_pow, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hp_sq : p ^ 2 ≤ 4 := by nlinarith
    linarith
  · let q : ℝ := p / (p - 1)
    have hq_conj : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hq : 1 < q := (Real.holderConjugate_iff.mp hq_conj.symm).1
    have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ hpm]; linarith
    letI : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le⟩
    let Tq := CauchyLp.boundedSzego q hq
    have hsymm := orthogonal_extension_norm_symm (SzegoSection.hardy 2) hp hq_conj T Tq
      (CauchyLp.agrees_with_orthogonal p hp) (CauchyLp.agrees_with_orthogonal q hq)
    have hlo_q := bidisc_extension_norm_lower_all_le_two q hq hq2 Tq
      (CauchyLp.agrees_with_orthogonal q hq)
    have hq_sub : q - 1 = 1 / (p - 1) := by dsimp [q]; field_simp [hpm.ne']; ring
    have hlo1 : (1 / (18432 * Real.exp 3)) * (p - 1) ^ 2 ≤ ‖T‖ := by
      have heq_lo : (1 / (18432 * Real.exp 3)) * (p - 1) ^ 2 =
          1 / (18432 * Real.exp 3 * (q - 1) ^ 2) := by
        rw [hq_sub]
        field_simp [hpm.ne', (Real.exp_pos 3).ne']
      rw [hsymm, heq_lo]
      exact hlo_q
    have hlo2 : (1 / (73728 * Real.exp 3)) * p ^ 2 ≤ ‖T‖ := by
      refine le_trans ?_ hlo1
      have hp_half : (p / 2) ^ 2 ≤ (p - 1) ^ 2 := by nlinarith
      have h73728 : (1 / (73728 * Real.exp 3)) * p ^ 2 =
          (1 / (18432 * Real.exp 3)) * (p / 2) ^ 2 := by ring
      rw [h73728]
      exact mul_le_mul_of_nonneg_left hp_half (by positivity)
    have hhi : ‖T‖ ≤ 16384 * p ^ 2 := by
      have hmax : max p (p / (p - 1)) = p :=
        max_eq_left ((div_le_iff₀ hpm).mpr (by nlinarith))
      rwa [hmax] at hupper
    exact ⟨hlo1, hlo2, hhi⟩

/-! ## 2. Explicit Finite-Measure Yano Extrapolation Theorem -/

/-- **Core Yano Power Inequality:**
For every `u ≥ 0` and integer `m ≥ 1`, `u^{(m + 1) / (m + 2)} ≤ 2 u + 2^{-m / 2}`. -/
theorem yano_power_ineq {u : ℝ} (hu : 0 ≤ u) {m : ℕ} (hm : 1 ≤ m) :
    u ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ 2 * u + (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) + 2 := by linarith
  have hexp_pos : 0 < ((m : ℝ) + 1) / ((m : ℝ) + 2) := div_pos (by linarith) hden
  by_cases hsmall : u ≤ (2 : ℝ) ^ (-(m : ℝ))
  · have h1 := Real.rpow_le_rpow hu hsmall hexp_pos.le
    rw [← Real.rpow_mul zero_le_two] at h1
    have hexp_le : -(m : ℝ) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ -(m : ℝ) / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hden zero_lt_two]
      nlinarith
    have h2 : (2 : ℝ) ^ (-(m : ℝ) * (((m : ℝ) + 1) / ((m : ℝ) + 2))) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    linarith [h1.trans h2]
  · push_neg at hsmall
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hsmall.le
    have hexp_split : ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 + (-(1 / ((m : ℝ) + 2))) := by
      field_simp [hden.ne']
      ring
    rw [hexp_split, Real.rpow_add hu_pos, Real.rpow_one]
    have hinv_lt : u⁻¹ ≤ (2 : ℝ) ^ (m : ℝ) := by
      have h := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hsmall.le
      rwa [← Real.rpow_neg zero_le_two, neg_neg] at h
    have hrpow_inv : u ^ (-(1 / ((m : ℝ) + 2))) ≤ 2 := by
      rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
      calc (u⁻¹) ^ (1 / ((m : ℝ) + 2))
          ≤ ((2 : ℝ) ^ (m : ℝ)) ^ (1 / ((m : ℝ) + 2)) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hu_pos.le) hinv_lt (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 2)) := by
            rw [← Real.rpow_mul zero_le_two, mul_one_div]
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hden).mpr (by linarith))
        _ = 2 := Real.rpow_one 2
    have hmul : u * u ^ (-(1 / ((m : ℝ) + 2))) ≤ 2 * u := by
      nlinarith [mul_le_mul_of_nonneg_left hrpow_inv hu_pos.le]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-(m : ℝ) / 2)]

/-- Summability of `j ↦ ((j + 2 : ℝ)^n) * 2^{-(j + 1) / 2}`. -/
theorem summable_yano_noise (n : ℕ) :
    Summable (fun j : ℕ => (((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hgeom : Summable (fun k : ℕ => (k : ℝ) ^ n * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_of_nonneg hq0])
  have hshift := (hgeom.comp_injective (add_left_injective 2)).mul_left (q⁻¹)
  refine hshift.congr (fun j => ?_)
  dsimp [Function.comp_def, q]
  push_cast
  have hq_pow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j + 2) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((j : ℝ) + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    push_cast
    rfl
  have hq_inv : ((2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg zero_le_two, neg_neg]
  rw [hq_pow, hq_inv, mul_left_comm, ← Real.rpow_add zero_lt_two]
  congr 2
  ring

/-- Explicit additive constant `K_0(M_0, C_0, n)` in finite-measure Yano extrapolation (`eq. (1.4)`). -/
def yanoConst0 (M0 C0 : ℝ) (n : ℕ) : ℝ :=
  Real.exp 1 * M0 +
    max 1 M0 * C0 * ∑' j : ℕ, (((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)

/-- Explicit multiplicative constant `K_1(M_0, C_0, n)` in finite-measure Yano extrapolation (`eq. (1.4)`). -/
def yanoConst1 (M0 C0 : ℝ) (n : ℕ) : ℝ :=
  2 ^ (n + 1) * Real.exp 2 * max 1 M0 * C0

/-- Height-layer `0` (`‖f x‖ < e`) in Yano extrapolation. -/
def yanoLayer0 {X : Type*} (f : X → ℂ) (x : X) : ℂ :=
  if ‖f x‖ < Real.exp 1 then f x else 0

/-- Height-layer `j + 1` (`e^{j+1} ≤ ‖f x‖ < e^{j+2}`) in Yano extrapolation. -/
def yanoLayerSucc {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) : ℂ :=
  if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2) then f x else 0

private theorem measurable_yanoLayer0 {X : Type*} [MeasurableSpace X] {f : X → ℂ}
    (hf : Measurable f) : Measurable (yanoLayer0 f) :=
  Measurable.ite (measurableSet_lt hf.norm measurable_const) hf measurable_const

private theorem measurable_yanoLayerSucc {X : Type*} [MeasurableSpace X] {f : X → ℂ}
    (hf : Measurable f) (j : ℕ) : Measurable (yanoLayerSucc f j) :=
  Measurable.ite ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_lt hf.norm measurable_const)) hf measurable_const

private theorem norm_yanoLayer0_le {X : Type*} (f : X → ℂ) (x : X) :
    ‖yanoLayer0 f x‖ ≤ Real.exp 1 := by
  unfold yanoLayer0
  split_ifs with h
  · exact h.le
  · simp [(Real.exp_pos 1).le]

private theorem norm_yanoLayerSucc_le {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) :
    ‖yanoLayerSucc f j x‖ ≤ Real.exp ((j : ℝ) + 2) := by
  unfold yanoLayerSucc
  split_ifs with h
  · exact h.2.le
  · simp [(Real.exp_pos _).le]

private theorem yano_partial_sum_eq_cut {X : Type*} (f : X → ℂ) (N : ℕ) (x : X) :
    yanoLayer0 f x + (∑ j ∈ Finset.range N, yanoLayerSucc f j x) =
      if ‖f x‖ < Real.exp ((N : ℝ) + 1) then f x else 0 := by
  induction N with
  | zero =>
      simp [yanoLayer0]
  | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      unfold yanoLayerSucc
      push_cast
      have hmono : Real.exp ((N : ℝ) + 1) < Real.exp ((N : ℝ) + 1 + 1) :=
        Real.exp_lt_exp.mpr (by linarith)
      have heq2 : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
      rw [heq2] at hmono
      by_cases h1 : ‖f x‖ < Real.exp ((N : ℝ) + 1)
      · have h2 : ‖f x‖ < Real.exp ((N : ℝ) + 1 + 1) :=
          h1.trans (Real.exp_lt_exp.mpr (by linarith))
        have hnot : ¬(Real.exp ((N : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((N : ℝ) + 2)) :=
          fun hc => not_le_of_gt h1 hc.1
        simp [h1, h2, hnot]
      · push_neg at h1
        by_cases h2 : ‖f x‖ < Real.exp ((N : ℝ) + 2)
        · have h2' : ‖f x‖ < Real.exp ((N : ℝ) + 1 + 1) := by rwa [heq2]
          simp [not_lt_of_ge h1, h1, h2, h2']
        · have h2' : ¬(‖f x‖ < Real.exp ((N : ℝ) + 1 + 1)) := by rwa [heq2]
          simp [not_lt_of_ge h1, h2, h2']

/-- **Single-Layer `L^1` Estimate in Yano Extrapolation:**
Under `‖P g‖_{L^p(μ)} ≤ C_0 / (p - 1)^n * ‖g‖_{L^p(μ)}` (`1 < p ≤ 2`), the `(j + 1)`-th layer satisfies
`‖P (yanoLayerSucc f j)‖_{L^1(μ)} ≤ max 1 M_0 * C_0 * ((j+2)^n 2^{-(j+1)/2} + 2^{n+1} e^2 ∫_{layer j} ‖f‖ (log⁺ ‖f‖)^n)`. -/
private theorem yano_layerSucc_L1_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hLp : ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (g : X → ℂ) (hg_meas : Measurable g) (B : ℝ)
      (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (P ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C0 / (p - 1) ^ n) * eLpNorm g (ENNReal.ofReal p) μ)
    {f : X → ℂ} (hf : Measurable f) (j : ℕ) :
    let g := yanoLayerSucc f j
    let hg2 : MemLp g 2 μ := MemLp.of_bound (measurable_yanoLayerSucc hf j).aestronglyMeasurable
      (Real.exp ((j : ℝ) + 2)) (Eventually.of_forall (norm_yanoLayerSucc_le f j))
    let hg1 : MemLp (P (hg2.toLp g)) 1 μ := (Lp.memLp (P (hg2.toLp g))).mono_exponent (by norm_num)
    let m : ℕ := j + 1
    ‖hg1.toLp (P (hg2.toLp g))‖ ≤
      max 1 (μ.real univ) * C0 * (((m : ℝ) + 1) ^ n * (2 : ℝ) ^ (-(m : ℝ) / 2)) +
        yanoConst1 (μ.real univ) C0 n *
          ∫ x, (if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
            then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) ∂μ := by
  intro g hg2 hg1 m
  let p : ℝ := 1 + 1 / ((m : ℝ) + 1)
  have hm1 : 1 ≤ m := Nat.succ_pos j
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hp1 : 1 < p := by dsimp [p]; linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]
  have hp2 : p ≤ 2 := by
    dsimp [p]
    have : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hp0 : 0 < p := by linarith
  have hp_eq : p = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by dsimp [p]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
  have hp_inv : 1 / p = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by rw [hp_eq, one_div_div]
  have h1_sub_inv : 1 - 1 / p = 1 / ((m : ℝ) + 2) := by
    have hden : (m : ℝ) + 2 ≠ 0 := by linarith
    rw [hp_inv]
    field_simp [hden]
    ring
  have hpm_inv : 1 / (p - 1) = (m : ℝ) + 1 := by
    dsimp [p]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
  -- Hölder from `L^p(μ)` to `L^1(μ)` on `P (hg2.toLp g)`
  have hone_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hone_le_p
    (Lp.aestronglyMeasurable (P (hg2.toLp g))) (μ := μ)
  have hbound_p := hLp p hp1 hp2 g (measurable_yanoLayerSucc hf j)
    (Real.exp ((j : ℝ) + 2)) (norm_yanoLayerSucc_le f j)
  -- Bound `eLpNorm g (ofReal p) μ ≤ ofReal (exp(m + 1) * μ_m^{1/p})`
  let Em : Set X := {x : X | Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)}
  have hEm_meas : MeasurableSet Em :=
    (measurableSet_le measurable_const hf.norm).inter (measurableSet_lt hf.norm measurable_const)
  let μm : ℝ := μ.real Em
  have hμm_nn : 0 ≤ μm := ENNReal.toReal_nonneg
  have hg_lp : eLpNorm g (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((Real.exp ((m : ℝ) + 2) * μm) ^ (((m : ℝ) + 1) / ((m : ℝ) + 2))) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (measurable_yanoLayerSucc hf j).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hlin_le : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ≤
        ENNReal.ofReal ((Real.exp ((j : ℝ) + 2)) ^ p) * μ Em := by
      have hpnt : ∀ x : X, ‖g x‖ₑ ^ p ≤
          Em.indicator (fun _ => ENNReal.ofReal ((Real.exp ((j : ℝ) + 2)) ^ p)) x := by
        intro x
        dsimp [g, yanoLayerSucc]
        by_cases hx : x ∈ Em
        · rw [Set.indicator_of_mem hx]
          have hx' : Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2) := hx
          rw [if_pos hx', ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx'.2.le hp0.le)
        · rw [Set.indicator_of_notMem hx]
          have hx' : ¬(Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)) := hx
          rw [if_neg hx', enorm_zero, ENNReal.zero_rpow_of_pos hp0]
      exact (lintegral_mono hpnt).trans (lintegral_indicator_const hEm_meas _).le
    have hμEm_eq : μ Em = ENNReal.ofReal μm := (ENNReal.ofReal_toReal (measure_ne_top μ Em)).symm
    rw [hμEm_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le p)] at hlin_le
    have hrpow := ENNReal.rpow_le_rpow hlin_le (one_div_nonneg.mpr hp0.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)] at hrpow
    refine hrpow.trans_eq ?_
    congr 1
    have hjm : (j : ℝ) + 2 = (m : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [hjm, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le p) hμm_nn,
      ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hp0.ne', Real.rpow_one, hp_inv,
      Real.mul_rpow (Real.exp_pos _).le hμm_nn, ← Real.exp_mul]
    congr 2
    field_simp [show (m : ℝ) + 2 ≠ 0 by linarith]
  -- Combine ENNReal inequalities and take `.toReal`
  have hμ_univ_eq : μ univ = ENNReal.ofReal (μ.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
  have h1_norm : ENNReal.ofReal ‖hg1.toLp (P (hg2.toLp g))‖ =
      eLpNorm (P (hg2.toLp g)) 1 μ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hg1.eLpNorm_lt_top.ne]
  have henn_chain : eLpNorm (P (hg2.toLp g)) 1 μ ≤
      ENNReal.ofReal ((μ.real univ) ^ (1 / ((m : ℝ) + 2)) * (C0 * ((m : ℝ) + 1) ^ n) *
        (Real.exp ((m : ℝ) + 2) * μm) ^ (((m : ℝ) + 1) / ((m : ℝ) + 2))) := by
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, div_one, h1_sub_inv, hμ_univ_eq,
      ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg) (by positivity)] at hH
    have hc_rew : C0 / (p - 1) ^ n = C0 * ((m : ℝ) + 1) ^ n := by
      rw [div_eq_mul_one_div, ← one_div_pow, hpm_inv]
    rw [hc_rew] at hbound_p
    calc eLpNorm (P (hg2.toLp g)) 1 μ
        ≤ eLpNorm (P (hg2.toLp g)) (ENNReal.ofReal p) μ *
            ENNReal.ofReal ((μ.real univ) ^ (1 / ((m : ℝ) + 2))) := hH
      _ ≤ (ENNReal.ofReal (C0 * ((m : ℝ) + 1) ^ n) *
            ENNReal.ofReal ((Real.exp ((m : ℝ) + 2) * μm) ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)))) *
            ENNReal.ofReal ((μ.real univ) ^ (1 / ((m : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right (hbound_p.trans (mul_le_mul_of_nonneg_left hg_lp zero_le')) zero_le'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htoReal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1_norm.le.trans henn_chain)
  -- Apply `yano_power_ineq` and bound `μ_m` by integral on `Em`
  have hyano := yano_power_ineq (u := Real.exp ((m : ℝ) + 2) * μm) (by positivity) hm1
  have hM_pow : (μ.real univ) ^ (1 / ((m : ℝ) + 2)) ≤ max 1 (μ.real univ) := by
    by_cases hM1 : μ.real univ ≤ 1
    · calc (μ.real univ) ^ (1 / ((m : ℝ) + 2))
          ≤ (1 : ℝ) ^ (1 / ((m : ℝ) + 2)) :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg hM1 (by positivity)
        _ = 1 := Real.one_rpow _
        _ ≤ max 1 (μ.real univ) := le_max_left _ _
    · push_neg at hM1
      calc (μ.real univ) ^ (1 / ((m : ℝ) + 2))
          ≤ (μ.real univ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1.le ((div_le_one (by linarith)).mpr (by linarith))
        _ = μ.real univ := Real.rpow_one _
        _ ≤ max 1 (μ.real univ) := le_max_right _ _
  -- Relate `((m : ℝ) + 1)^n * (2 * exp(m + 2) * μm)` to the layer integral
  have hlayer_int : ((m : ℝ) + 1) ^ n * (2 * (Real.exp ((m : ℝ) + 2) * μm)) ≤
      2 ^ (n + 1) * Real.exp 2 *
        ∫ x, (if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
          then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) ∂μ := by
    have hm1_le : ((m : ℝ) + 1) ^ n ≤ 2 ^ n * (m : ℝ) ^ n := by
      have : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      calc ((m : ℝ) + 1) ^ n ≤ (2 * (m : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) this n
        _ = 2 ^ n * (m : ℝ) ^ n := mul_pow _ _ _
    let layerMod : X → ℝ := fun x =>
      if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
      then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0
    have hlayer_meas : Measurable layerMod := by
      have heq : layerMod = Em.indicator (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) := by
        funext x
        by_cases hx : x ∈ Em
        · rw [Set.indicator_of_mem hx]; dsimp [layerMod]; exact if_pos hx
        · rw [Set.indicator_of_notMem hx]; dsimp [layerMod]; exact if_neg hx
      rw [heq]
      exact (hf.norm.mul ((Real.continuous_posLog.measurable.comp hf.norm).pow_const n)).indicator hEm_meas
    have hlayer_int_ok : Integrable layerMod μ := by
      refine MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hlayer_meas.aestronglyMeasurable
        (Real.exp ((j : ℝ) + 2) * ((j : ℝ) + 2) ^ n) (Eventually.of_forall (fun x => ?_)))
      rw [Real.norm_eq_abs]
      dsimp only [layerMod]
      split_ifs with hx
      · rw [abs_of_nonneg (mul_nonneg (norm_nonneg _)
          (pow_nonneg (Real.posLog_nonneg (x := ‖f x‖)) n))]
        have hpos_log : Real.posLog ‖f x‖ ≤ (j : ℝ) + 2 := by
          have hl := Real.posLog_le_posLog (by linarith [norm_nonneg (f x)]) hx.2.le
          have h1 : (1 : ℝ) ≤ |Real.exp ((j : ℝ) + 2)| := by
            rw [abs_of_pos (Real.exp_pos _)]; exact Real.one_le_exp (by positivity)
          rwa [Real.posLog_eq_log h1, Real.log_exp] at hl
        exact mul_le_mul hx.2.le (pow_le_pow_left₀ (Real.posLog_nonneg (x := ‖f x‖)) hpos_log n)
          (pow_nonneg (Real.posLog_nonneg (x := ‖f x‖)) n) (Real.exp_pos _).le
      · rw [abs_zero]; positivity
    have hpnt_lo : ∀ x : X,
        Em.indicator (fun _ => Real.exp (m : ℝ) * (m : ℝ) ^ n) x ≤ layerMod x := by
      intro x
      dsimp [layerMod]
      by_cases hx : x ∈ Em
      · rw [Set.indicator_of_mem hx]
        have hx' : Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2) := hx
        rw [if_pos hx']
        have hjm : (j : ℝ) + 1 = (m : ℝ) := by dsimp [m]; push_cast; ring
        rw [← hjm]
        have h1 : (1 : ℝ) ≤ |Real.exp ((j : ℝ) + 1)| := by
          rw [abs_of_pos (Real.exp_pos _)]; exact Real.one_le_exp (by positivity)
        have hlog_ge : (j : ℝ) + 1 ≤ Real.posLog ‖f x‖ := by
          have hl := Real.posLog_le_posLog (by linarith [Real.exp_pos ((j : ℝ) + 1)]) hx'.1
          rwa [Real.posLog_eq_log h1, Real.log_exp] at hl
        exact mul_le_mul hx'.1 (pow_le_pow_left₀ (by positivity) hlog_ge n)
          (pow_nonneg (by positivity) n) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬(Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)) := hx
        rw [if_neg hx']
    have hconst_int : Integrable (Em.indicator (fun _ : X => Real.exp (m : ℝ) * (m : ℝ) ^ n)) μ :=
      (integrable_const _).indicator hEm_meas
    have hint_mono := integral_mono hconst_int hlayer_int_ok hpnt_lo
    rw [integral_indicator_const _ hEm_meas, smul_eq_mul] at hint_mono
    have hexp_m2 : Real.exp ((m : ℝ) + 2) = Real.exp 2 * Real.exp (m : ℝ) := by
      rw [add_comm, Real.exp_add]
    calc ((m : ℝ) + 1) ^ n * (2 * (Real.exp ((m : ℝ) + 2) * μm))
        ≤ (2 ^ n * (m : ℝ) ^ n) * (2 * (Real.exp 2 * Real.exp (m : ℝ) * μm)) := by
          rw [hexp_m2]
          exact mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 2 ^ (n + 1) * Real.exp 2 * (μm * (Real.exp (m : ℝ) * (m : ℝ) ^ n)) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ (n + 1) * Real.exp 2 * ∫ x, layerMod x ∂μ :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
  calc ‖hg1.toLp (P (hg2.toLp g))‖
      ≤ (μ.real univ) ^ (1 / ((m : ℝ) + 2)) * (C0 * ((m : ℝ) + 1) ^ n) *
          (Real.exp ((m : ℝ) + 2) * μm) ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) := htoReal
    _ ≤ max 1 (μ.real univ) * (C0 * ((m : ℝ) + 1) ^ n) *
          (2 * (Real.exp ((m : ℝ) + 2) * μm) + (2 : ℝ) ^ (-(m : ℝ) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hM_pow (by positivity)) hyano
          (by positivity) (by positivity)
    _ = max 1 (μ.real univ) * C0 * (((m : ℝ) + 1) ^ n * (2 : ℝ) ^ (-(m : ℝ) / 2)) +
          max 1 (μ.real univ) * C0 * (((m : ℝ) + 1) ^ n * (2 * (Real.exp ((m : ℝ) + 2) * μm))) := by
        ring
    _ ≤ max 1 (μ.real univ) * C0 * (((m : ℝ) + 1) ^ n * (2 : ℝ) ^ (-(m : ℝ) / 2)) +
          max 1 (μ.real univ) * C0 *
            (2 ^ (n + 1) * Real.exp 2 *
              ∫ x, (if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
                then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) ∂μ) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left hlayer_int
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hC0)) _
    _ = _ := by
        unfold yanoConst1
        ring

private theorem ae_ball_range {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : ℕ → X → Prop}
    (h : ∀ j : ℕ, ∀ᵐ x ∂μ, P j x) :
    ∀ N : ℕ, ∀ᵐ x ∂μ, ∀ j ∈ Finset.range N, P j x
  | 0 => Eventually.of_forall (fun _ _ hj => absurd hj (Finset.notMem_empty _))
  | N + 1 => by
      filter_upwards [ae_ball_range h N, h N] with x hx1 hx2 j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
      · exact hx1 j (Finset.mem_range.mpr hlt)
      · exact hx2

private theorem yano_construct_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hP_contr : ∀ y : Lp ℂ 2 μ, ‖P y‖ ≤ ‖y‖)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hLp : ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (g : X → ℂ) (hg_meas : Measurable g) (B : ℝ)
      (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (P ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C0 / (p - 1) ^ n) * eLpNorm g (ENNReal.ofReal p) μ)
    (f : X → ℂ) (hf : Measurable f)
    (hmod : Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ) :
    ∃ u : Lp ℂ 1 μ,
      ‖u‖ ≤ yanoConst0 (μ.real univ) C0 n +
        yanoConst1 (μ.real univ) C0 n * (∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) ∧
      (∀ hf2 : MemLp f 2 μ, (u : X → ℂ) =ᵐ[μ] P (hf2.toLp f)) := by
  let K0 := yanoConst0 (μ.real univ) C0 n
  let K1 := yanoConst1 (μ.real univ) C0 n
  let g0 := yanoLayer0 f
  have hg0_2 : MemLp g0 2 μ := MemLp.of_bound (measurable_yanoLayer0 hf).aestronglyMeasurable
    (Real.exp 1) (Eventually.of_forall (norm_yanoLayer0_le f))
  have hg0_1 : MemLp (P (hg0_2.toLp g0)) 1 μ :=
    (Lp.memLp (P (hg0_2.toLp g0))).mono_exponent (by norm_num)
  let u0 : Lp ℂ 1 μ := hg0_1.toLp (P (hg0_2.toLp g0))
  have hu0_norm : ‖u0‖ ≤ Real.exp 1 * μ.real univ := by
    have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (Lp.aestronglyMeasurable (P (hg0_2.toLp g0))) (μ := μ)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat, show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num,
      (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)] at hH
    have h1 : ENNReal.ofReal ‖u0‖ ≤
        ENNReal.ofReal (‖P (hg0_2.toLp g0)‖ * (μ.real univ) ^ (1 / 2 : ℝ)) := by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal hg0_1.eLpNorm_lt_top.ne,
        ENNReal.ofReal_mul (norm_nonneg _), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
      exact hH
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hP_le : ‖P (hg0_2.toLp g0)‖ ≤ Real.exp 1 * (μ.real univ) ^ (1 / 2 : ℝ) := by
      refine (hP_contr _).trans ?_
      rw [Lp.norm_toLp]
      have he2 : eLpNorm g0 2 μ ≤ ENNReal.ofReal (Real.exp 1 * (μ.real univ) ^ (1 / 2 : ℝ)) := by
        have hb := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (C := Real.exp 1)
          (measurable_yanoLayer0 hf).aestronglyMeasurable
          (Eventually.of_forall (norm_yanoLayer0_le f))
        rw [(ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm, ENNReal.toReal_ofNat,
          ← one_div, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)] at hb
        exact hb.trans_eq (congrArg ENNReal.ofReal (mul_comm _ _))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he2).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ‖u0‖ ≤ (Real.exp 1 * (μ.real univ) ^ (1 / 2 : ℝ)) * (μ.real univ) ^ (1 / 2 : ℝ) :=
          h2.trans (mul_le_mul_of_nonneg_right hP_le (by positivity))
      _ = Real.exp 1 * ((μ.real univ) ^ (1 / 2 : ℝ) * (μ.real univ) ^ (1 / 2 : ℝ)) := by ring
      _ = Real.exp 1 * μ.real univ := by
          rw [← Real.rpow_add_of_nonneg (show 0 ≤ μ.real univ from ENNReal.toReal_nonneg) (by norm_num) (by norm_num)]
          norm_num
  let g_succ : ℕ → X → ℂ := fun j => yanoLayerSucc f j
  have hg_succ_2 : ∀ j : ℕ, MemLp (g_succ j) 2 μ := fun j =>
    MemLp.of_bound (measurable_yanoLayerSucc hf j).aestronglyMeasurable
      (Real.exp ((j : ℝ) + 2)) (Eventually.of_forall (norm_yanoLayerSucc_le f j))
  have hg_succ_1 : ∀ j : ℕ, MemLp (P ((hg_succ_2 j).toLp (g_succ j))) 1 μ := fun j =>
    (Lp.memLp (P ((hg_succ_2 j).toLp (g_succ j)))).mono_exponent (by norm_num)
  let u_succ : ℕ → Lp ℂ 1 μ := fun j => (hg_succ_1 j).toLp (P ((hg_succ_2 j).toLp (g_succ j)))
  let layerInt : ℕ → ℝ := fun j =>
    ∫ x, (if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
      then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) ∂μ
  have hlayerInt_nn : ∀ j : ℕ, 0 ≤ layerInt j := fun j =>
    integral_nonneg (fun x => by
      split_ifs <;> positivity [Real.posLog_nonneg (x := ‖f x‖)])
  have hlayerInt_sum_le : ∀ s : Finset ℕ,
      (∑ j ∈ s, layerInt j) ≤ ∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ := by
    intro s
    have h_int_each : ∀ j : ℕ, Integrable
        (fun x => if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
          then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) μ := by
      intro j
      have hm_j : Measurable (fun x : X =>
          if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
          then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) :=
        Measurable.ite
          ((measurableSet_le measurable_const hf.norm).inter
            (measurableSet_lt hf.norm measurable_const))
          (hf.norm.mul ((Real.continuous_posLog.measurable.comp hf.norm).pow_const n))
          measurable_const
      refine hmod.mono' hm_j.aestronglyMeasurable ?_
      exact Eventually.of_forall (fun x => by
        split_ifs
        · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
            (pow_nonneg (Real.posLog_nonneg (x := ‖f x‖)) n))]
        · rw [norm_zero]
          exact mul_nonneg (norm_nonneg _) (pow_nonneg (Real.posLog_nonneg (x := ‖f x‖)) n))
    rw [← integral_finsetSum s (fun j _ => h_int_each j)]
    refine integral_mono (integrable_finsetSum s (fun j _ => h_int_each j)) hmod (fun x => ?_)
    by_cases hex : ∃ j ∈ s, Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
    · obtain ⟨j0, hj0_s, hj0_bd⟩ := hex
      rw [Finset.sum_eq_single j0]
      · rw [if_pos hj0_bd]
      · intro j _ hne
        have hdisj : ¬(Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)) := by
          intro hjb
          rcases lt_trichotomy j j0 with hlt | rfl | hgt
          · have : (j : ℝ) + 2 ≤ (j0 : ℝ) + 1 := by
              have : j + 1 ≤ j0 := hlt
              have : (j : ℝ) + 1 ≤ (j0 : ℝ) := by exact_mod_cast this
              linarith
            exact not_lt_of_ge ((Real.exp_le_exp.mpr this).trans hj0_bd.1) hjb.2
          · exact hne rfl
          · have : (j0 : ℝ) + 2 ≤ (j : ℝ) + 1 := by
              have : j0 + 1 ≤ j := hgt
              have : (j0 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
              linarith
            exact not_lt_of_ge ((Real.exp_le_exp.mpr this).trans hjb.1) hj0_bd.2
        rw [if_neg hdisj]
      · intro hnot; exact absurd hj0_s hnot
    · push_neg at hex
      have hzero : (∑ j ∈ s, if Real.exp ((j : ℝ) + 1) ≤ ‖f x‖ ∧ ‖f x‖ < Real.exp ((j : ℝ) + 2)
          then ‖f x‖ * (Real.posLog ‖f x‖) ^ n else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have := hex j hj
          split_ifs with hc
          · exact absurd hc.2 (not_lt_of_ge (this hc.1))
          · rfl)
      rw [hzero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (Real.posLog_nonneg (x := ‖f x‖)) n)
  have hlayerInt_summ : Summable layerInt :=
    summable_of_sum_le hlayerInt_nn hlayerInt_sum_le
  have hnoise_summ : Summable (fun j : ℕ =>
      max 1 (μ.real univ) * C0 * ((((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2))) :=
    (summable_yano_noise n).mul_left (max 1 (μ.real univ) * C0)
  have hu_each : ∀ j : ℕ, ‖u_succ j‖ ≤
      max 1 (μ.real univ) * C0 * ((((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)) +
        K1 * layerInt j := by
    intro j
    have hb := yano_layerSucc_L1_bound hn P hC0 hLp hf j
    have hcast1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    have hcast2 : -((j + 1 : ℕ) : ℝ) / 2 = -((j : ℝ) + 1) / 2 := by push_cast; ring
    simpa only [u_succ, g_succ, layerInt, K1, hcast1, hcast2] using hb
  have hu_summ_norm : Summable (fun j : ℕ => ‖u_succ j‖) :=
    (hnoise_summ.add (hlayerInt_summ.mul_left K1)).of_nonneg_of_le
      (fun _ => norm_nonneg _) hu_each
  let u : Lp ℂ 1 μ := u0 + ∑' j : ℕ, u_succ j
  have hu_norm : ‖u‖ ≤ K0 + K1 * (∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) := by
    have htsum_int : (∑' j : ℕ, layerInt j) ≤ ∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ :=
      Real.tsum_le_of_sum_le hlayerInt_nn hlayerInt_sum_le
    calc ‖u‖ ≤ ‖u0‖ + ‖∑' j : ℕ, u_succ j‖ := norm_add_le _ _
      _ ≤ ‖u0‖ + ∑' j : ℕ, ‖u_succ j‖ := add_le_add_right (norm_tsum_le_tsum_norm hu_summ_norm) _
      _ ≤ Real.exp 1 * μ.real univ +
            ∑' j : ℕ, (max 1 (μ.real univ) * C0 *
              ((((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)) + K1 * layerInt j) :=
          add_le_add hu0_norm (hu_summ_norm.tsum_le_tsum hu_each
            (hnoise_summ.add (hlayerInt_summ.mul_left K1)))
      _ = (Real.exp 1 * μ.real univ +
            max 1 (μ.real univ) * C0 *
              ∑' j : ℕ, (((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)) +
            K1 * ∑' j : ℕ, layerInt j := by
          rw [hnoise_summ.tsum_add (hlayerInt_summ.mul_left K1), tsum_mul_left, tsum_mul_left, add_assoc]
      _ ≤ K0 + K1 * (∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left htsum_int (by dsimp [K1]; unfold yanoConst1; positivity)) _
  refine ⟨u, hu_norm, fun hf2 => ?_⟩
  have hL1_lim : Tendsto (fun N : ℕ => u0 + ∑ j ∈ Finset.range N, u_succ j) atTop (𝓝 u) :=
    tendsto_const_nhds.add hu_summ_norm.of_norm.hasSum.tendsto_sum_nat
  let cutN : ℕ → X → ℂ := fun N x => if ‖f x‖ < Real.exp ((N : ℝ) + 1) then f x else 0
  have hcut_mem2 : ∀ N : ℕ, MemLp (cutN N) 2 μ := fun N =>
    MemLp.of_bound (Measurable.ite (measurableSet_lt hf.norm measurable_const) hf measurable_const).aestronglyMeasurable
      (Real.exp ((N : ℝ) + 1)) (Eventually.of_forall (fun x => by
        dsimp [cutN]; split_ifs with h; exact h.le; simp [(Real.exp_pos _).le]))
  have hcut_L2_eq : ∀ N : ℕ,
      hg0_2.toLp g0 + (∑ j ∈ Finset.range N, (hg_succ_2 j).toLp (g_succ j)) =
        (hcut_mem2 N).toLp (cutN N) := by
    intro N
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hg0_2.toLp g0) (∑ j ∈ Finset.range N, (hg_succ_2 j).toLp (g_succ j)),
      hg0_2.coeFn_toLp, Lp.coeFn_finsetSum (Finset.range N) (fun j => (hg_succ_2 j).toLp (g_succ j)),
      ae_ball_range (fun j => (hg_succ_2 j).coeFn_toLp) N,
      (hcut_mem2 N).coeFn_toLp] with x hadd h0 hsum hall hcut
    rw [hadd, Pi.add_apply, h0, hsum, Finset.sum_apply, hcut]
    have hsum_val : (∑ j ∈ Finset.range N, (hg_succ_2 j).toLp (g_succ j) x) =
        ∑ j ∈ Finset.range N, g_succ j x :=
      Finset.sum_congr rfl (fun j hj => hall j hj)
    rw [hsum_val]
    exact yano_partial_sum_eq_cut f N x
  have hpart_ae : ∀ N : ℕ,
      ((u0 + ∑ j ∈ Finset.range N, u_succ j : Lp ℂ 1 μ) : X → ℂ) =ᵐ[μ]
        P ((hcut_mem2 N).toLp (cutN N)) := by
    intro N
    rw [← hcut_L2_eq N, map_add, map_sum]
    filter_upwards [Lp.coeFn_add u0 (∑ j ∈ Finset.range N, u_succ j), hg0_1.coeFn_toLp,
      Lp.coeFn_finsetSum (Finset.range N) u_succ,
      ae_ball_range (fun j => (hg_succ_1 j).coeFn_toLp) N,
      Lp.coeFn_add (P (hg0_2.toLp g0)) (∑ j ∈ Finset.range N, P ((hg_succ_2 j).toLp (g_succ j))),
      Lp.coeFn_finsetSum (Finset.range N) (fun j => P ((hg_succ_2 j).toLp (g_succ j)))]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_apply, h5, Pi.add_apply, h6, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => h4 j hj)
  have hcut_tend2 : Tendsto (fun N : ℕ => (hcut_mem2 N).toLp (cutN N)) atTop (𝓝 (hf2.toLp f)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' cutN hcut_mem2 f hf2]
    let F2 : ℕ → X → ℝ := fun N x => ‖cutN N x - f x‖ ^ (2 : ℝ)
    have hdom2 : Integrable (fun x : X => ‖f x‖ ^ (2 : ℝ)) μ := by
      simpa using hf2.integrable_norm_rpow (by norm_num) (by norm_num)
    have hF2_meas : ∀ N : ℕ, AEStronglyMeasurable (F2 N) μ := fun N =>
      (Real.continuous_rpow_const zero_le_two).comp_aestronglyMeasurable
        (((hcut_mem2 N).aestronglyMeasurable.sub hf2.aestronglyMeasurable).norm)
    have hF2_bd : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖F2 N x‖ ≤ ‖f x‖ ^ (2 : ℝ) := fun N =>
      Eventually.of_forall (fun x => by
        dsimp [F2, cutN]
        split_ifs <;> simp)
    have hF2_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => F2 N x) atTop (𝓝 0) :=
      Eventually.of_forall (fun x => by
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [eventually_gt_atTop ⌈Real.posLog ‖f x‖⌉₊] with N hN
        have hlt_exp : ‖f x‖ < Real.exp ((N : ℝ) + 1) := by
          by_cases hx1 : ‖f x‖ ≤ 1
          · exact hx1.trans_lt (Real.one_lt_exp_iff.mpr (by positivity))
          · push_neg at hx1
            rw [← Real.exp_log (lt_trans zero_lt_one hx1)]
            apply Real.exp_lt_exp.mpr
            have hpos : Real.log ‖f x‖ = Real.posLog ‖f x‖ :=
              (Real.posLog_eq_log (by rw [abs_of_pos (lt_trans zero_lt_one hx1)]; exact hx1.le)).symm
            rw [hpos]
            have hc : Real.posLog ‖f x‖ ≤ (N : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast hN.le)
            linarith
        dsimp [F2, cutN]
        simp [hlt_exp])
    have hlim_int := tendsto_integral_of_dominated_convergence (F := F2) (bound := fun x => ‖f x‖ ^ (2 : ℝ))
      hF2_meas hdom2 hF2_bd hF2_lim
    have hlim0 : Tendsto (fun N : ℕ => ∫ x, F2 N x ∂μ) atTop (𝓝 0) := by simpa using hlim_int
    have hrz := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hlim0
    have hez := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrz
    have heq_e2 : ∀ N : ℕ, eLpNorm (cutN N - f) 2 μ =
        ENNReal.ofReal ((∫ x, F2 N x ∂μ) ^ (2 : ℝ)⁻¹) := by
      intro N
      rw [((hcut_mem2 N).sub hf2).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      norm_num [F2]
    simp_rw [heq_e2]
    simpa [Function.comp_def] using hez
  have hP_tend2 : Tendsto (fun N : ℕ => P ((hcut_mem2 N).toLp (cutN N))) atTop (𝓝 (P (hf2.toLp f))) :=
    (P.continuous.tendsto _).comp hcut_tend2
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_Lp hL1_lim)
    (TendstoInMeasure.congr_left (fun N => (hpart_ae N).symm) (tendstoInMeasure_of_tendsto_Lp hP_tend2))

/-- **Explicit Finite-Measure Yano Extrapolation Theorem (Modular & Luxemburg):**
Let `(X, μ)` be a finite measure space, `n ≥ 1`, and `P : L^2(μ) →L[ℂ] L^2(μ)` an `L^2` contraction
(`∀ y, ‖P y‖ ≤ ‖y‖`) satisfying `‖P g‖_{L^p(μ)} ≤ C_0 / (p - 1)^n * ‖g‖_{L^p(μ)}` across `1 < p ≤ 2`
for all bounded measurable `g : X → ℂ`. Then there is a map `P_ext` assigning to every measurable `f`
with `Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖)^n) μ` an element `P_ext f ∈ L^1(μ)` such that:
1. Agreement on `L^2(μ)`: if `MemLp f 2 μ`, `(P_ext f : X → ℂ) =ᵐ[μ] P (hf2.toLp f)`;
2. Modular inequality (`eq. (1.14)`):
   `‖P_ext f‖ ≤ yanoConst0 (μ.real univ) C_0 n + yanoConst1 (μ.real univ) C_0 n * ∫ ‖f‖ (log⁺ ‖f‖)^n dμ`;
3. Homogeneous scaling & Luxemburg norm inequality: for every measurable `f` and `λ > 0` with
   `(∫ (‖f‖ / λ) (1 + log⁺(‖f‖ / λ))^n dμ) ≤ 1`, `‖P_ext f‖ ≤ (yanoConst0 + yanoConst1) * λ`, and hence
   `‖P_ext f‖ ≤ (yanoConst0 + yanoConst1) * sInf {λ > 0 | ∫ (‖f‖/λ)(1 + log⁺(‖f‖/λ))^n dμ ≤ 1}`
   whenever `Integrable (fun x => ‖f x‖ * (1 + Real.posLog ‖f x‖)^n) μ`. -/
theorem yano_extrapolation_finite_measure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hP_contr : ∀ y : Lp ℂ 2 μ, ‖P y‖ ≤ ‖y‖)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hLp : ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (g : X → ℂ) (hg_meas : Measurable g) (B : ℝ)
      (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (P ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C0 / (p - 1) ^ n) * eLpNorm g (ENNReal.ofReal p) μ) :
    let K0 := yanoConst0 (μ.real univ) C0 n
    let K1 := yanoConst1 (μ.real univ) C0 n
    -- (A) Bounded / L^2 modular and Luxemburg inequalities directly on `P y`
    (∀ (f : X → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 μ),
      Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ →
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤
        K0 + K1 * ∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) ∧
    (∀ (f : X → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 μ),
      Integrable (fun x => ‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) μ →
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤
        (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ x, (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n ∂μ) ≤ 1}) ∧
    -- (B) Full `L(log⁺ L)^n(μ) → L^1(μ)` series extension `P_1`
    (∀ (f : X → ℂ) (hf : Measurable f),
      Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ →
      ∃ u : Lp ℂ 1 μ,
        ‖u‖ ≤ K0 + K1 * (∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) ∧
        (∀ hf2 : MemLp f 2 μ, (u : X → ℂ) =ᵐ[μ] P (hf2.toLp f))) := by
  intro K0 K1
  have hconstruct := yano_construct_series hn P hP_contr hC0 hLp
  have hpartA : ∀ (f : X → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 μ),
      Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ →
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤
        K0 + K1 * ∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ := by
    intro f hf hf2 hmod
    obtain ⟨u, hu_norm, hu_ae⟩ := hconstruct f hf hmod
    have hint_eq : (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) = ‖u‖ := by
      rw [Lp.norm_def,
        (Lp.memLp u).eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top,
        ENNReal.toReal_one, inv_one]
      simp_rw [Real.rpow_one]
      rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae hf2] with x hx
      rw [hx]
    rwa [hint_eq]
  refine ⟨hpartA, fun f hf hf2 hphi => ?_, hconstruct⟩
  have hK_pos : 0 ≤ K0 + K1 := by
    dsimp [K0, K1]
    unfold yanoConst0 yanoConst1
    refine add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))) (by positivity)
  -- Show admissible set `{lam > 0 | ∫ (‖f‖/lam)(1 + log⁺(‖f‖/lam))^n ≤ 1}` is nonempty
  let I_phi : ℝ := ∫ x, ‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n ∂μ
  let lam0 : ℝ := max 1 I_phi
  have hlam0_ge1 : 1 ≤ lam0 := le_max_left _ _
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le zero_lt_one hlam0_ge1
  have hadm_nonempty : {lam : ℝ | 0 < lam ∧
      (∫ x, (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n ∂μ) ≤ 1}.Nonempty := by
    refine ⟨lam0, hlam0_pos, ?_⟩
    have hpnt : ∀ x : X,
        (‖f x‖ / lam0) * (1 + Real.posLog (‖f x‖ / lam0)) ^ n ≤
          (‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) / lam0 := by
      intro x
      rw [div_mul_eq_mul_div]
      have hp1 : 0 ≤ 1 + Real.posLog (‖f x‖ / lam0) := by
        linarith [Real.posLog_nonneg (x := ‖f x‖ / lam0)]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hp1
            (add_le_add_right (Real.posLog_le_posLog
              (by linarith [div_nonneg (norm_nonneg (f x)) hlam0_pos.le])
              (div_le_self (norm_nonneg _) hlam0_ge1)) 1) n)
          (norm_nonneg _)) hlam0_pos.le
    have hint_div : Integrable
        (fun x : X => (‖f x‖ / lam0) * (1 + Real.posLog (‖f x‖ / lam0)) ^ n) μ := by
      refine (hphi.div_const lam0).mono'
        (((hf.norm.div_const lam0).mul
          ((measurable_const.add (Real.continuous_posLog.measurable.comp (hf.norm.div_const lam0))).pow_const n)).aestronglyMeasurable) ?_
      exact Eventually.of_forall (fun x => by
        have hp1 : 0 ≤ 1 + Real.posLog (‖f x‖ / lam0) := by
          linarith [Real.posLog_nonneg (x := ‖f x‖ / lam0)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) hlam0_pos.le)
          (pow_nonneg hp1 n))]
        exact hpnt x)
    calc (∫ x, (‖f x‖ / lam0) * (1 + Real.posLog (‖f x‖ / lam0)) ^ n ∂μ)
        ≤ ∫ x, (‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) / lam0 ∂μ :=
          integral_mono hint_div (hphi.div_const lam0) hpnt
      _ = I_phi / lam0 := integral_div lam0 _
      _ ≤ 1 := (div_le_one hlam0_pos).mpr (le_max_right _ _)
  -- For any admissible `lam > 0`, apply `hpartA` to `((lam⁻¹ : ℝ) : ℂ) • f`
  have hscaled_le : ∀ lam ∈ {lam : ℝ | 0 < lam ∧
      (∫ x, (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n ∂μ) ≤ 1},
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤ (K0 + K1) * lam := by
    rintro lam ⟨hlam_pos, hlam_unit⟩
    let c : ℂ := ((lam⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = lam⁻¹ := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    let fs : X → ℂ := fun x => c * f x
    have hfs_meas : Measurable fs := measurable_const.mul hf
    have hfs_2 : MemLp fs 2 μ := hf2.const_mul c
    have hfs_norm : ∀ x : X, ‖fs x‖ = ‖f x‖ / lam := by
      intro x; dsimp [fs]; rw [norm_mul, hc_norm, div_eq_inv_mul]
    -- Integrability of `(‖f x‖ / lam) * (1 + posLog (‖f x‖ / lam))^n`:
    -- Bounded by `max(1, 1 / lam^{n+1})`? Even simpler: `(1 + posLog (t / lam))^n ≤ (1 + posLog (1/lam) + posLog t)^n ≤ 2^n ((1 + posLog(1/lam))^n + (1 + posLog t)^n)`!
    have hphi_scaled_int : Integrable
        (fun x : X => (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n) μ := by
      let A_c : ℝ := 1 + Real.posLog (1 / lam)
      have hAc_pos : 1 ≤ A_c := by dsimp [A_c]; linarith [Real.posLog_nonneg (x := 1 / lam)]
      have hpnt_dom : ∀ x : X,
          (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n ≤
            (A_c ^ n / lam) * (‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) := by
        intro x
        have hpos_prod : Real.posLog (‖f x‖ / lam) ≤ Real.posLog (1 / lam) + Real.posLog ‖f x‖ := by
          rw [div_eq_inv_mul, ← one_div]
          exact Real.posLog_mul
        have hbase : 1 + Real.posLog (‖f x‖ / lam) ≤ A_c * (1 + Real.posLog ‖f x‖) := by
          dsimp [A_c]
          nlinarith [Real.posLog_nonneg (x := 1 / lam), Real.posLog_nonneg (x := ‖f x‖)]
        have hp1 : 0 ≤ 1 + Real.posLog (‖f x‖ / lam) := by
          linarith [Real.posLog_nonneg (x := ‖f x‖ / lam)]
        calc (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n
            ≤ (‖f x‖ / lam) * (A_c * (1 + Real.posLog ‖f x‖)) ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hp1 hbase n)
                (div_nonneg (norm_nonneg _) hlam_pos.le)
          _ = (A_c ^ n / lam) * (‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) := by
              rw [mul_pow]; ring
      refine (hphi.const_mul (A_c ^ n / lam)).mono'
        (((hf.norm.div_const lam).mul
          ((measurable_const.add (Real.continuous_posLog.measurable.comp (hf.norm.div_const lam))).pow_const n)).aestronglyMeasurable) ?_
      exact Eventually.of_forall (fun x => by
        have hp1 : 0 ≤ 1 + Real.posLog (‖f x‖ / lam) := by
          linarith [Real.posLog_nonneg (x := ‖f x‖ / lam)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) hlam_pos.le)
          (pow_nonneg hp1 n))]
        exact hpnt_dom x)
    have hmod_scaled_int : Integrable (fun x : X => ‖fs x‖ * (Real.posLog ‖fs x‖) ^ n) μ := by
      refine hphi_scaled_int.mono'
        ((hfs_meas.norm.mul ((Real.continuous_posLog.measurable.comp hfs_meas.norm).pow_const n)).aestronglyMeasurable) ?_
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (pow_nonneg (Real.posLog_nonneg (x := ‖fs x‖)) n)), hfs_norm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.posLog_nonneg (x := ‖f x‖ / lam))
            (by linarith [Real.posLog_nonneg (x := ‖f x‖ / lam)]) n)
          (div_nonneg (norm_nonneg _) hlam_pos.le))
    have hmod_le1 : (∫ x, ‖fs x‖ * (Real.posLog ‖fs x‖) ^ n ∂μ) ≤ 1 := by
      refine (integral_mono hmod_scaled_int hphi_scaled_int (fun x => ?_)).trans hlam_unit
      rw [hfs_norm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.posLog_nonneg (x := ‖f x‖ / lam))
          (by linarith [Real.posLog_nonneg (x := ‖f x‖ / lam)]) n)
        (div_nonneg (norm_nonneg _) hlam_pos.le)
    have hA_fs := hpartA fs hfs_meas hfs_2 hmod_scaled_int
    have hP_smul : P (hfs_2.toLp fs) = c • P (hf2.toLp f) := by
      have htoLp_eq : hfs_2.toLp fs = c • hf2.toLp f := by
        apply Lp.ext
        filter_upwards [hfs_2.coeFn_toLp, Lp.coeFn_smul c (hf2.toLp f), hf2.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
      rw [htoLp_eq, map_smul]
    have hint_smul : (∫ x, ‖(P (hfs_2.toLp fs)) x‖ ∂μ) =
        lam⁻¹ * ∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ := by
      rw [hP_smul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (P (hf2.toLp f))] with x hx
      rw [hx, Pi.smul_apply, norm_smul, hc_norm]
    rw [hint_smul] at hA_fs
    have hbound1 : lam⁻¹ * (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤ K0 + K1 := by
      calc lam⁻¹ * (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ)
          ≤ K0 + K1 * (∫ x, ‖fs x‖ * (Real.posLog ‖fs x‖) ^ n ∂μ) := hA_fs
        _ ≤ K0 + K1 * 1 := add_le_add_right
            (mul_le_mul_of_nonneg_left hmod_le1 (by dsimp [K1]; unfold yanoConst1; positivity)) _
        _ = K0 + K1 := by ring
    calc (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ)
        = lam * (lam⁻¹ * ∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) := by field_simp [hlam_pos.ne']
      _ ≤ lam * (K0 + K1) := mul_le_mul_of_nonneg_left hbound1 hlam_pos.le
      _ = (K0 + K1) * lam := mul_comm _ _
  by_cases hK0 : K0 + K1 = 0
  · obtain ⟨lam_w, hmem_w⟩ := hadm_nonempty
    have := hscaled_le lam_w hmem_w
    rw [hK0, zero_mul] at this
    have hnn_int : 0 ≤ ∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    rw [le_antisymm this hnn_int, hK0, zero_mul]
  · have hK_strict : 0 < K0 + K1 := lt_of_le_of_ne hK_pos (Ne.symm hK0)
    rw [← div_le_iff₀' hK_strict]
    exact le_csInf hadm_nonempty (fun lam hlam => (div_le_iff₀' hK_strict).mpr (hscaled_le lam hlam))

/-- **Unconditional Bidisc (`n = 2`) Zygmund–Orlicz `L(log⁺ L)^2(∂𝔻^2) → L^1(∂𝔻^2)` Endpoint
(cf. Knopf 1989, Corollary 3.4):**
Applies `yano_extrapolation_finite_measure` to `P = (SzegoSection.hardy 2).starProjection` using
the unconditional `65536 / (p - 1)^2` upper bound of `CauchyLp.boundedSzego`. -/
theorem bidisc_orlicz_endpoint_bounds :
    let σ2 := PolydiscMoments.surface 2
    let K0 := yanoConst0 (4 * Real.pi ^ 2) 65536 2
    let K1 := yanoConst1 (4 * Real.pi ^ 2) 65536 2
    (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ2),
      Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ 2) σ2 →
      (∫ z, ‖((SzegoSection.hardy 2).starProjection (hf2.toLp f)) z‖ ∂σ2) ≤
        K0 + K1 * ∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ 2 ∂σ2) ∧
    (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ2),
      Integrable (fun z => ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ 2) σ2 →
      (∫ z, ‖((SzegoSection.hardy 2).starProjection (hf2.toLp f)) z‖ ∂σ2) ≤
        (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ 2 ∂σ2) ≤ 1}) ∧
    (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f),
      Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ 2) σ2 →
      ∃ u : Lp ℂ 1 σ2,
        ‖u‖ ≤ K0 + K1 * (∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ 2 ∂σ2) ∧
        (∀ hf2 : MemLp f 2 σ2,
          (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ2] (SzegoSection.hardy 2).starProjection (hf2.toLp f))) := by
  intro σ2 K0 K1
  let P2 : Lp ℂ 2 σ2 →L[ℂ] Lp ℂ 2 σ2 := (SzegoSection.hardy 2).starProjection
  have hP2_contr : ∀ y : Lp ℂ 2 σ2, ‖P2 y‖ ≤ ‖y‖ :=
    fun y => (SzegoSection.hardy 2).norm_starProjection_apply_le y
  have hLp2 : ∀ (p : ℝ), 1 < p → p ≤ 2 →
      ∀ (g : (Fin 2 → ℂ) → ℂ) (hg_meas : Measurable g) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (P2 ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) σ2 ≤
        ENNReal.ofReal (65536 / (p - 1) ^ 2) * eLpNorm g (ENNReal.ofReal p) σ2 := by
    intro p hp1 hp2 g hg_meas B hg_bd
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le⟩
    let hg_p : MemLp g (ENNReal.ofReal p) σ2 :=
      MemLp.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall hg_bd)
    let hg_2 : MemLp g 2 σ2 :=
      MemLp.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall hg_bd)
    have hxy : (hg_p.toLp g : (Fin 2 → ℂ) → ℂ) =ᵐ[σ2] hg_2.toLp g :=
      hg_p.coeFn_toLp.trans hg_2.coeFn_toLp.symm
    have hag := CauchyLp.agrees_with_orthogonal p hp1 (hg_p.toLp g) (hg_2.toLp g) hxy
    have hub := (bidisc_szego_norm_all_exponents p hp1).2.1 hp2
    have hnorm_le : ‖CauchyLp.boundedSzego p hp1 (hg_p.toLp g)‖ ≤
        (65536 / (p - 1) ^ 2) * ‖hg_p.toLp g‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hub.2 (norm_nonneg _))
    have henn := ENNReal.ofReal_le_ofReal hnorm_le
    rw [ENNReal.ofReal_mul (by positivity), Lp.norm_def, Lp.norm_toLp,
      ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
      ENNReal.ofReal_toReal hg_p.eLpNorm_lt_top.ne,
      eLpNorm_congr_ae hag] at henn
    exact henn
  have hmass : σ2.real univ = 4 * Real.pi ^ 2 := by
    dsimp [σ2]
    rw [surface_real_univ 2]
    ring
  have hyano := yano_extrapolation_finite_measure (by decide : 1 ≤ 2) P2 hP2_contr
    (by norm_num : (0 : ℝ) ≤ 65536) hLp2
  dsimp only at hyano
  rwa [hmass] at hyano

end PolydiscSharp
