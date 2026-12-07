/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Stopping-Time `T_τ*` Minimax Duality, Star-Shaped Focal `≤ e / (e - 1)` Bounds, and Radial `≤ 4` Bounds

This file formalizes the `t = 0` stopping-time minimax duality framework and its unconditional
dimension-free geometric consequences:

1. **Measure-theoretic `T_τ*` dual certification and weak-`(1, 1)` lower bound:**
   For any positive kernel family `K_t(x, z)`, Tonelli's theorem on `(E, μ) × (Z, ν)` shows that
   if `∫_Z K_{τ(y)}(y, z) dν(z) ≥ α` on `E`, then `α m_X(E) ≤ (sup_z m_X(E) (T_τ* μ)(z)) ν(Z)` for
   every probability measure `μ` concentrated on `E`; conversely, exhibiting a probability measure
   `μ` on `E` with `m_X(E) (T_τ* μ)(z) ≤ C` certifies `α m_X(E) ≤ C ‖f‖_{L¹(Z)}`.
2. **Exact finite-set linear-programming minimax / Farkas identity:**
   For every `M, N ≥ 1` and real matrix `A: Fin M → Fin N → ℝ`,
   `min_{w ∈ Δ_M} max_j ∑_i w_i A_{ij} = max_{p ∈ Δ_N} min_i ∑_j A_{ij} p_j`,
   proved unconditionally via `geometric_hahn_banach_compact_closed`.
3. **Super-critical heat `z = 0` Bessel power-series bound and paraboloid outer micro-shell `< 2/(e - 1)`:**
   Gamma rising-factorial domination `Γ(n/2) β^k ≤ Γ(k + n/2)` (`0 ≤ β ≤ n/2`), `A_n ≥ A_2 = e`
   (`n ≥ 2`), and the outer micro-shell inequality `< (e/(e - 1)) · n/((n - 1) A_n) ≤ 2/(e - 1) < e/(e - 1)`
   on both forward (`τ(y) = ‖y‖²/(2n)`) and backward (`τ(y) = T - ‖y‖²/(2n)`, `T ≥ R₀²/n`) paraboloids,
   together with the direct sharp-ball star-shaped / annular focal bound `≤ e / (e - 1)` across all
   `n ≥ 1` on `EuclideanSpace ℝ (Fin n)`.
4. **Euclidean tangent-ball sector enclosure `volume D_{t, ρ} ≤ 2 volume (ball 0 ρ)` & radial `≤ 4` bound:**
   Self-contained proof across all `n ≥ 1` that the radially star-convex hull `D_{t, ρ}` around
   `‖z‖ = t` of `ball (t • e₁) ρ` has Lebesgue measure at most `2 ω_n ρⁿ`, together with the 1D
   two-chain interval covering bound `≤ 2` yielding `2 × 2 = 4` for radial measures (`Menárguez & Soria 1992`).
-/
import EuclideanMaximal.Defs
import EuclideanMaximal.SpectorStockdaleBridge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory Real Filter
open scoped ENNReal BigOperators Topology InnerProductSpace

namespace EuclideanMaximal

/-! ## 1. Measure-Theoretic `T_τ*` Stopping-Time Dual Certification and Lower Bound -/

/-- **Stopping-time `T_τ*` minimax lower bound via Tonelli's theorem:**
if `E ⊆ X` satisfies `∀ y ∈ E, ENNReal.ofReal α ≤ ∫⁻ z, K y z ∂ν` for an `SFinite` measure `ν` on `Z`,
then for every probability measure `μ` concentrated on `E` (`μ Eᶜ = 0`),
`ENNReal.ofReal α * m_X E ≤ (⨆ z: Z, m_X E * ∫⁻ y in E, K y z ∂μ) * ν univ`. -/
theorem stopping_time_minimax_lower_bound
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (m_X : Measure X) (ν : Measure Z) [SFinite ν]
    (E : Set X) (hE_meas : MeasurableSet E)
    (K : X → Z → ENNReal) (hK_meas : Measurable (Function.uncurry K))
    {α : ℝ} (hα_Witness : ∀ y ∈ E, ENNReal.ofReal α ≤ ∫⁻ z, K y z ∂ν)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ_supp : μ Eᶜ = 0) :
    ENNReal.ofReal α * m_X E ≤
      (⨆ z : Z, m_X E * ∫⁻ y in E, K y z ∂μ) * ν univ := by
  have hμE : μ E = 1 := by
    have huniv : μ univ = μ E + μ Eᶜ := (measure_add_measure_compl hE_meas).symm
    rw [measure_univ, hμ_supp, add_zero] at huniv
    exact huniv.symm
  have h1 : ENNReal.ofReal α ≤ ∫⁻ y in E, (∫⁻ z, K y z ∂ν) ∂μ := by
    calc ENNReal.ofReal α
        = ENNReal.ofReal α * μ E := by rw [hμE, mul_one]
      _ = ∫⁻ _y in E, ENNReal.ofReal α ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in E, (∫⁻ z, K y z ∂ν) ∂μ := setLIntegral_mono' hE_meas fun y hy => hα_Witness y hy
  have hswap : ∫⁻ y in E, (∫⁻ z, K y z ∂ν) ∂μ = ∫⁻ z, (∫⁻ y in E, K y z ∂μ) ∂ν :=
    lintegral_lintegral_swap hK_meas.aemeasurable
  rw [hswap] at h1
  calc ENNReal.ofReal α * m_X E
      = m_X E * ENNReal.ofReal α := mul_comm _ _
    _ ≤ m_X E * ∫⁻ z, (∫⁻ y in E, K y z ∂μ) ∂ν := mul_le_mul_of_nonneg_left h1 zero_le
    _ = ∫⁻ z, (m_X E * ∫⁻ y in E, K y z ∂μ) ∂ν := by
          have hm_in : Measurable (fun z => ∫⁻ y in E, K y z ∂μ) :=
            hK_meas.lintegral_prod_left' (μ := μ.restrict E)
          rw [lintegral_const_mul'' _ hm_in.aemeasurable]
    _ ≤ ∫⁻ _z, (⨆ w : Z, m_X E * ∫⁻ y in E, K y w ∂μ) ∂ν :=
          lintegral_mono fun z => le_iSup (fun w : Z => m_X E * ∫⁻ y in E, K y w ∂μ) z
    _ = (⨆ w : Z, m_X E * ∫⁻ y in E, K y w ∂μ) * ν univ := lintegral_const _

/-- **Stopping-time `T_τ*` dual certification of weak-type `(1, 1)`:**
if `E ⊆ X` has a measurable stopping kernel `K y z = K_{τ(y)}(y, z)` such that
`∀ y ∈ E, ENNReal.ofReal α ≤ ∫⁻ z, K y z * ‖f z‖ₑ ∂m_Z`, and `μ` is a probability measure
concentrated on `E` satisfying `∀ᵐ z ∂m_Z, m_X E * ∫⁻ y in E, K y z ∂μ ≤ ENNReal.ofReal C`,
then `ENNReal.ofReal α * m_X E ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂m_Z`. -/
theorem stopping_time_dual_weak_one_one_certification
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (m_X : Measure X) (m_Z : Measure Z) [SFinite m_Z]
    (E : Set X) (hE_meas : MeasurableSet E)
    (K : X → Z → ENNReal) (hK_meas : Measurable (Function.uncurry K))
    (f : Z → ℝ) (hf_meas : AEMeasurable (fun z => ‖f z‖ₑ) m_Z)
    {α C : ℝ}
    (hα_Witness : ∀ y ∈ E, ENNReal.ofReal α ≤ ∫⁻ z, K y z * ‖f z‖ₑ ∂m_Z)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ_supp : μ Eᶜ = 0)
    (hdual : ∀ᵐ z ∂m_Z, m_X E * (∫⁻ y in E, K y z ∂μ) ≤ ENNReal.ofReal C) :
    ENNReal.ofReal α * m_X E ≤ ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂m_Z := by
  have hμE : μ E = 1 := by
    have huniv : μ univ = μ E + μ Eᶜ := (measure_add_measure_compl hE_meas).symm
    rw [measure_univ, hμ_supp, add_zero] at huniv
    exact huniv.symm
  have hprod_meas : AEMeasurable (Function.uncurry fun y z => K y z * ‖f z‖ₑ)
      ((μ.restrict E).prod m_Z) :=
    hK_meas.aemeasurable.mul (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h1 : ENNReal.ofReal α ≤ ∫⁻ y in E, (∫⁻ z, K y z * ‖f z‖ₑ ∂m_Z) ∂μ := by
    calc ENNReal.ofReal α
        = ENNReal.ofReal α * μ E := by rw [hμE, mul_one]
      _ = ∫⁻ _y in E, ENNReal.ofReal α ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in E, (∫⁻ z, K y z * ‖f z‖ₑ ∂m_Z) ∂μ :=
            setLIntegral_mono' hE_meas fun y hy => hα_Witness y hy
  rw [lintegral_lintegral_swap hprod_meas] at h1
  have hinner : ∀ z : Z, ∫⁻ y in E, K y z * ‖f z‖ₑ ∂μ = (∫⁻ y in E, K y z ∂μ) * ‖f z‖ₑ :=
    fun z => lintegral_mul_const'' _ (hK_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
  simp_rw [hinner] at h1
  have hmeas_pot : AEMeasurable (fun z => (∫⁻ y in E, K y z ∂μ) * ‖f z‖ₑ) m_Z :=
    (hK_meas.lintegral_prod_left' (μ := μ.restrict E)).aemeasurable.mul hf_meas
  calc ENNReal.ofReal α * m_X E
      = m_X E * ENNReal.ofReal α := mul_comm _ _
    _ ≤ m_X E * ∫⁻ z, (∫⁻ y in E, K y z ∂μ) * ‖f z‖ₑ ∂m_Z :=
          mul_le_mul_of_nonneg_left h1 zero_le
    _ = ∫⁻ z, m_X E * ((∫⁻ y in E, K y z ∂μ) * ‖f z‖ₑ) ∂m_Z := by
          rw [lintegral_const_mul'' _ hmeas_pot]
    _ = ∫⁻ z, (m_X E * ∫⁻ y in E, K y z ∂μ) * ‖f z‖ₑ ∂m_Z := by
          refine lintegral_congr fun z => (mul_assoc _ _ _).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal C * ‖f z‖ₑ ∂m_Z := by
          refine lintegral_mono_ae (hdual.mono fun z hz => ?_)
          exact mul_le_mul_of_nonneg_right hz zero_le
    _ = ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ∂m_Z := lintegral_const_mul'' _ hf_meas

/-! ## 2. Exact Finite-Set Discrete LP Minimax / Farkas Identity -/

/-- Standard probability simplex `Δ_M` in `Fin M → ℝ`. -/
def probSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin M, w i = 1}

theorem probSimplex_nonempty {M : ℕ} (hM : 0 < M) : (probSimplex M).Nonempty := by
  let i0 : Fin M := ⟨0, hM⟩
  refine ⟨Pi.single i0 1, ?_, ?_⟩
  · intro i
    by_cases h : i = i0
    · subst h; simp
    · simp [h]
  · simp [i0]

theorem convex_probSimplex (M : ℕ) : Convex ℝ (probSimplex M) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

theorem isCompact_probSimplex (M : ℕ) : IsCompact (probSimplex M) := by
  have hsub : probSimplex M =
      Set.Icc (0 : Fin M → ℝ) (fun _ => 1) ∩ {w : Fin M → ℝ | ∑ i : Fin M, w i = 1} := by
    ext w
    simp only [probSimplex, Set.mem_inter_iff, Set.mem_Icc, Set.mem_setOf_eq, Pi.zero_apply]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0, fun i => ?_⟩, h1⟩
      have hle : w i ≤ ∑ j : Fin M, w j :=
        Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      linarith
    · rintro ⟨⟨h0, _⟩, h1⟩
      exact ⟨h0, h1⟩
  rw [hsub]
  refine isCompact_Icc.inter_right ?_
  have hcont_sum : Continuous (fun w : Fin M → ℝ => ∑ i : Fin M, w i) := by fun_prop
  exact isClosed_eq hcont_sum continuous_const

/-- **Exact Finite-Set Discrete LP Minimax Theorem (von Neumann / Farkas Duality):**
For all `M, N ≥ 1` and any real matrix `A: Fin M → Fin N → ℝ`, both primal and dual optima on the
probability simplices `Δ_M` and `Δ_N` are attained and coincide:
`min_{w ∈ Δ_M} max_{j} ∑_i w_i A_{ij} = max_{p ∈ Δ_N} min_{i} ∑_j A_{ij} p_j`. -/
theorem finite_lp_minimax_duality {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (A : Fin M → Fin N → ℝ) :
    let hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let hN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    ∃ w_star ∈ probSimplex M, ∃ p_star ∈ probSimplex N,
      (∀ w ∈ probSimplex M,
        Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w_star i * A i j) ≤
          Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w i * A i j)) ∧
      (∀ p ∈ probSimplex N,
        Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p j) ≤
          Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p_star j)) ∧
      Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w_star i * A i j) =
        Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p_star j) := by
  intro hM_ne hN_ne
  let primalObj : (Fin M → ℝ) → ℝ := fun w =>
    Finset.univ.sup' hN_ne (fun j => ∑ i : Fin M, w i * A i j)
  let dualObj : (Fin N → ℝ) → ℝ := fun p =>
    Finset.univ.inf' hM_ne (fun i => ∑ j : Fin N, A i j * p j)
  have hcont_primal : Continuous primalObj :=
    Continuous.finset_sup'_apply _ fun j _ => by fun_prop
  have hcont_dual : Continuous dualObj :=
    Continuous.finset_inf'_apply _ fun i _ => by fun_prop
  obtain ⟨w_star, hw_mem, hw_min⟩ :=
    (isCompact_probSimplex M).exists_isMinOn (probSimplex_nonempty hM) hcont_primal.continuousOn
  obtain ⟨p_star, hp_mem, hp_max⟩ :=
    (isCompact_probSimplex N).exists_isMaxOn (probSimplex_nonempty hN) hcont_dual.continuousOn
  refine ⟨w_star, hw_mem, p_star, hp_mem, fun w hw => hw_min hw, fun p hp => hp_max hp, ?_⟩
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    set γ : ℝ := (dualObj p_star + primalObj w_star) / 2
    have hγ_gt_dual : dualObj p_star < γ := by dsimp [γ]; linarith
    have hγ_lt_primal : γ < primalObj w_star := by dsimp [γ]; linarith
    let L : (Fin M → ℝ) → (Fin N → ℝ) := fun w j => ∑ i : Fin M, w i * A i j
    have hL_cont : Continuous L := by fun_prop
    let S : Set (Fin N → ℝ) := L '' probSimplex M
    let T : Set (Fin N → ℝ) := {v : Fin N → ℝ | ∀ j : Fin N, v j ≤ γ}
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂, convex_probSimplex M hw₁ hw₂ ha hb hab, ?_⟩
      ext j
      dsimp only [L]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hS_comp : IsCompact S := (isCompact_probSimplex M).image hL_cont
    have hT_conv : Convex ℝ T := by
      intro x hx y hy a b ha hb hab j
      calc a * x j + b * y j ≤ a * γ + b * γ :=
            add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
        _ = (a + b) * γ := by ring
        _ = γ := by rw [hab, one_mul]
    have hT_closed : IsClosed T := by
      have hTeq : T = ⋂ j : Fin N, {v : Fin N → ℝ | v j ≤ γ} := by ext v; simp [T]
      rw [hTeq]
      exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hT
      have hle : primalObj w ≤ γ := (Finset.sup'_le_iff hN_ne _).2 fun j _ => hT j
      have hmin := isMinOn_iff.1 hw_min w hw
      linarith
    obtain ⟨f_sep, u, v, hfS, huv, hfT⟩ :=
      geometric_hahn_banach_compact_closed hS_conv hS_comp hT_conv hT_closed hdisj
    -- `f_sep < u` on `S`, `u < v`, and `v < f_sep` on `T`; set `c j = -f_sep (Pi.single j 1)`
    let c : Fin N → ℝ := fun j => -f_sep (Pi.single j 1)
    have hf_decomp : ∀ y : Fin N → ℝ, -f_sep y = ∑ j : Fin N, y j * c j := by
      intro y
      have hy : y = ∑ j : Fin N, y j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, c]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hc_nonneg : ∀ j : Fin N, 0 ≤ c j := by
      intro j
      by_contra hneg
      push_neg at hneg
      -- Since `c j < 0`, `f_sep (Pi.single j 1) = -c j > 0`; subtracting `t • e_j` drives `f_sep` below `v`!
      have hpos_f : 0 < -c j := by linarith
      set t : ℝ := max 0 ((f_sep (fun _ => γ) - v + 1) / (-c j))
      let y_t : Fin N → ℝ := (fun _ => γ) - t • Pi.single j 1
      have hy_t_T : y_t ∈ T := by
        intro k
        simp only [y_t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = j
        · subst hk; simp; positivity
        · simp [hk]
      have hgt := hfT y_t hy_t_T
      have hval : f_sep y_t = f_sep (fun _ => γ) - t * (-c j) := by
        simp only [y_t, map_sub, map_smul, smul_eq_mul, c]
        ring
      have ht_ge : (f_sep (fun _ => γ) - v + 1) / (-c j) ≤ t := le_max_right _ _
      have hmul_ge : f_sep (fun _ => γ) - v + 1 ≤ t * (-c j) :=
        (div_le_iff₀ hpos_f).1 ht_ge
      linarith
    have hconst_T : (fun _ : Fin N => γ) ∈ T := fun _ => le_rfl
    have hconst_bd : ∑ j : Fin N, γ * c j < -v := by
      have := hfT _ hconst_T
      have hd := hf_decomp (fun _ => γ)
      linarith
    have hsum_pos : 0 < ∑ j : Fin N, c j := by
      have hnn : 0 ≤ ∑ j : Fin N, c j := Finset.sum_nonneg fun j _ => hc_nonneg j
      rcases hnn.eq_or_lt with hzero | hpos
      · exfalso
        have hc0 : ∀ j : Fin N, c j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc_nonneg j).1 hzero.symm
          |> fun h j => h j (Finset.mem_univ j)
        obtain ⟨x0, hx0⟩ : S.Nonempty := (probSimplex_nonempty hM).image L
        have h1 := hfS x0 hx0
        have h2 : -f_sep x0 = 0 := by rw [hf_decomp]; simp [hc0]
        have h3 : -f_sep (fun _ => γ) = 0 := by rw [hf_decomp]; simp [hc0]
        have h4 := hfT _ hconst_T
        linarith
      · exact hpos
    set Z : ℝ := ∑ j : Fin N, c j
    let p_cand : Fin N → ℝ := fun j => c j / Z
    have hp_cand_mem : p_cand ∈ probSimplex N := by
      refine ⟨fun j => div_nonneg (hc_nonneg j) hsum_pos.le, ?_⟩
      simp only [p_cand, ← Finset.sum_div]
      exact div_self hsum_pos.ne'
    have hp_cand_gt : ∀ i : Fin M, γ < ∑ j : Fin N, A i j * p_cand j := by
      intro i
      have hwi : Pi.single i (1 : ℝ) ∈ probSimplex M := by
        refine ⟨fun k => by by_cases h : k = i <;> simp [h], by simp⟩
      have hLi : L (Pi.single i 1) ∈ S := ⟨Pi.single i 1, hwi, rfl⟩
      have hS_i := hfS _ hLi
      have hd_i := hf_decomp (L (Pi.single i 1))
      have hLi_eval : ∀ j : Fin N, L (Pi.single i 1) j = A i j := by
        intro j; simp [L, Pi.single_apply]
      simp_rw [hLi_eval] at hd_i
      have hsum_gt : γ * Z < ∑ j : Fin N, A i j * c j := by
        have hmul_sum : ∑ j : Fin N, γ * c j = γ * Z := (Finset.mul_sum _ _ _).symm
        linarith
      have hdiv_eq : ∑ j : Fin N, A i j * p_cand j = (∑ j : Fin N, A i j * c j) / Z := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by dsimp [p_cand]; ring
      rw [hdiv_eq, lt_div_iff₀ hsum_pos]
      exact hsum_gt
    have hinf_gt : γ < dualObj p_cand := (Finset.lt_inf'_iff hM_ne).2 fun i _ => hp_cand_gt i
    have hmax := isMaxOn_iff.1 hp_max p_cand hp_cand_mem
    linarith
  · calc dualObj p_star
        = (∑ i : Fin M, w_star i) * dualObj p_star := by rw [hw_mem.2, one_mul]
      _ = ∑ i : Fin M, w_star i * dualObj p_star := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin M, w_star i * (∑ j : Fin N, A i j * p_star j) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw_mem.1 i)
            exact Finset.inf'_le _ (Finset.mem_univ i)
      _ = ∑ j : Fin N, p_star j * (∑ i : Fin M, w_star i * A i j) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j : Fin N, p_star j * primalObj w_star := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp_mem.1 j)
            exact Finset.le_sup' (fun k => ∑ i : Fin M, w_star i * A i k) (Finset.mem_univ j)
      _ = (∑ j : Fin N, p_star j) * primalObj w_star := (Finset.sum_mul _ _ _).symm
      _ = primalObj w_star := by rw [hp_mem.2, one_mul]

/-! ## 3. Super-Critical Heat `z = 0` Bound, Paraboloid Outer Micro-Shell, & Star-Shaped Focal `< e/(e - 1)` -/

/-- Gamma rising-factorial bound: for `a > 0`, `0 ≤ β ≤ a`, and every `k: ℕ`,
`Γ(a) · β^k ≤ Γ(k + a)`. -/
theorem gamma_rising_factorial_ge_pow {a β : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ : β ≤ a)
    (k : ℕ) :
    Real.Gamma a * β ^ k ≤ Real.Gamma ((k : ℝ) + a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hka : 0 < (k : ℝ) + a := by positivity
    have heq : ((k + 1 : ℕ) : ℝ) + a = ((k : ℝ) + a) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hka.ne', pow_succ]
    calc Real.Gamma a * (β ^ k * β)
        = (Real.Gamma a * β ^ k) * β := by ring
      _ ≤ Real.Gamma ((k : ℝ) + a) * ((k : ℝ) + a) := by
            refine mul_le_mul ih (by linarith) hβ0 (Real.Gamma_pos_of_pos hka).le
      _ = ((k : ℝ) + a) * Real.Gamma ((k : ℝ) + a) := mul_comm _ _

/-- **Super-critical heat Bessel power-series bound (`z = 0` global maximum):**
for `n ≥ 1`, `r > 0`, `s ≥ r² / (2n)`, and `u ≥ 0`, setting `β = r² / (4s) ≤ n / 2`, the normalized
spherical-average Bessel power series is bounded above by `1` (attained at `u = 0`, i.e., `z = 0`). -/
theorem supercritical_heat_bessel_series_le_one {n : ℕ} (hn : 1 ≤ n)
    {r s u : ℝ} (hr : 0 < r) (hs : r ^ 2 / (2 * (n : ℝ)) ≤ s) (hu : 0 ≤ u) :
    let β := r ^ 2 / (4 * s)
    β ≤ (n : ℝ) / 2 ∧
      Real.exp (-u) *
        (∑' k : ℕ, (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) *
          β ^ k * (u ^ k / (k.factorial : ℝ))) ≤ 1 := by
  intro β
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr2_pos : 0 < r ^ 2 / (2 * (n : ℝ)) := by positivity
  have hs_pos : 0 < s := hr2_pos.trans_le hs
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ_le : β ≤ (n : ℝ) / 2 := by
    dsimp [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hs
    linarith
  refine ⟨hβ_le, ?_⟩
  have hterm_le : ∀ k : ℕ,
      (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) *
        β ^ k * (u ^ k / (k.factorial : ℝ)) ≤ u ^ k / (k.factorial : ℝ) := by
    intro k
    have hka : 0 < (k : ℝ) + (n : ℝ) / 2 := by positivity
    have hGpos : 0 < Real.Gamma ((k : ℝ) + (n : ℝ) / 2) := Real.Gamma_pos_of_pos hka
    have hcoef : (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) * β ^ k ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hGpos]
      exact gamma_rising_factorial_ge_pow (by positivity) hβ0 hβ_le k
    calc (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) * β ^ k *
          (u ^ k / (k.factorial : ℝ))
        ≤ 1 * (u ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = u ^ k / (k.factorial : ℝ) := one_mul _
  have hsum_exp : Summable (fun k : ℕ => u ^ k / (k.factorial : ℝ)) :=
    NormedSpace.expSeries_div_summable (𝔸 := ℝ) u
  have hsum_lhs : Summable (fun k : ℕ =>
      (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) *
        β ^ k * (u ^ k / (k.factorial : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) hterm_le hsum_exp
    have hka : 0 < (k : ℝ) + (n : ℝ) / 2 := by positivity
    have hG0 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hGk : 0 < Real.Gamma ((k : ℝ) + (n : ℝ) / 2) := Real.Gamma_pos_of_pos hka
    positivity
  have htsum_le :
      (∑' k : ℕ, (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((k : ℝ) + (n : ℝ) / 2)) *
        β ^ k * (u ^ k / (k.factorial : ℝ))) ≤ Real.exp u := by
    calc _ ≤ ∑' k : ℕ, u ^ k / (k.factorial : ℝ) := hsum_lhs.tsum_le_tsum hterm_le hsum_exp
      _ = NormedSpace.exp u := (congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) u).symm
      _ = Real.exp u := (congr_fun Real.exp_eq_exp_ℝ u).symm
  calc Real.exp (-u) * _
      ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos _).le
    _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
    _ = 1 := by simp

/-- `A_2 = e` and `e ≤ A_n` across all dimensions `n ≥ 2`. -/
theorem exp_one_le_A_n {n : ℕ} (hn : 2 ≤ n) :
    A_n 2 = rexp 1 ∧ rexp 1 ≤ A_n n := by
  have hA2 : A_n 2 = rexp 1 := by
    unfold A_n
    norm_num [Real.Gamma_two]
  refine ⟨hA2, ?_⟩
  have hstep : ∀ m : ℕ, 2 ≤ m → A_n m ≤ A_n (m + 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by exact_mod_cast (by omega : 0 < m + 2)
    unfold A_n
    have heq_arg : ((m + 2 : ℕ) : ℝ) / 2 + 1 = ((m : ℝ) / 2 + 1) + 1 := by push_cast; ring
    have hexp_arg : ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
    have hGstep : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1) =
        ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1) := by
      rw [heq_arg, Real.Gamma_add_one (by positivity)]
    have hrpow_step : (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ (((m + 2 : ℕ) : ℝ) / 2) =
        (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) * (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) := by
      rw [hexp_arg, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hGstep, hrpow_step]
    have hGm : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    -- Ratio is `((m/2 + 1) * (2e / (m + 2))) * ((m / (m + 2)) ^ (m / 2)) = e / (1 + 2/m)^{m/2} ≥ 1`
    have h1 : (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ rexp 1 := by
      calc (1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2)
          ≤ (rexp (2 / (m : ℝ))) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (2 / (m : ℝ))])
              (by positivity)
        _ = rexp ((2 / (m : ℝ)) * ((m : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = rexp 1 := by congr 1; field_simp
    have hratio : 1 ≤ rexp 1 * ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) := by
      have hinv : ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) =
          ((1 + 2 / (m : ℝ)) ^ ((m : ℝ) / 2))⁻¹ := by
        rw [← Real.inv_rpow (by positivity)]
        congr 1; push_cast; field_simp
      rw [hinv, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h1
    have hpow_split : (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) =
        (2 * rexp 1 / (m : ℝ)) ^ ((m : ℝ) / 2) *
          ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have hcancel : ((m : ℝ) / 2 + 1) * (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) = rexp 1 := by
      push_cast; field_simp
    calc Real.Gamma ((m : ℝ) / 2 + 1) * (2 * rexp 1 / (m : ℝ)) ^ ((m : ℝ) / 2)
        ≤ Real.Gamma ((m : ℝ) / 2 + 1) * (2 * rexp 1 / (m : ℝ)) ^ ((m : ℝ) / 2) *
            (rexp 1 * ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2)) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = Real.Gamma ((m : ℝ) / 2 + 1) *
            ((2 * rexp 1 / (m : ℝ)) ^ ((m : ℝ) / 2) *
              ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2)) * rexp 1 := by ring
      _ = Real.Gamma ((m : ℝ) / 2 + 1) *
            (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) * rexp 1 := by
          rw [← hpow_split]
      _ = ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1) *
            ((2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) *
              (2 * rexp 1 / ((m + 2 : ℕ) : ℝ))) := by
          linear_combination
            Real.Gamma ((m : ℝ) / 2 + 1) *
              (2 * rexp 1 / ((m + 2 : ℕ) : ℝ)) ^ ((m : ℝ) / 2) * hcancel.symm
  have hA3 : rexp 1 ≤ A_n 3 := by
    unfold A_n
    push_cast
    have hG3 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √π := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hrp3 : (2 * rexp 1 / (3 : ℝ)) ^ ((3 : ℝ) / 2) =
        (2 * rexp 1 / 3) * √(2 * rexp 1 / 3) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hG3, hrp3]
    have hsub : 2 ≤ √π * √(2 * rexp 1 / 3) := by
      rw [← Real.sqrt_mul pi_pos.le]
      apply Real.le_sqrt_of_sq_le
      have hpi := Real.pi_gt_three
      have he := Real.exp_one_gt_d9
      nlinarith
    have he0 : 0 < rexp 1 := Real.exp_pos 1
    nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction d using Nat.twoStepInduction with
  | zero => simpa using hA2.symm.le
  | one => simpa using hA3
  | more d ih _ => exact ih.trans (hstep (d + 2) (by omega))

/-- **Paraboloid Outer Micro-Shell Bound `< 2 / (e - 1) < e / (e - 1)` (`n ≥ 2`):**
on `E = closedBall 0 R₀ \ ball 0 r₀` (`0 < r₀ ≤ R₀ / 2`), for both forward (`τ(r) = r²/(2n)`)
and backward (`τ(r) = T - r²/(2n)`, `T ≥ R₀²/n`) paraboloids, `τ(r) ≥ r²/(2n)` holds across the
outer micro-shell `[R₀(1 - 1/n), R₀] ⊆ [r₀, R₀]`, `h_{τ(r)}(r e₁) ≤ (A_n ω_n rⁿ)⁻¹`, and the
closed-form outer micro-shell bound satisfies `< (e/(e-1)) · n/((n-1) A_n) ≤ 2/(e-1) < e/(e-1)`. -/
theorem paraboloid_outer_microshell_lt_two_div_exp_sub_one
    {n : ℕ} (hn : 2 ≤ n) {r₀ R₀ T : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R₀ / 2) (hT : R₀ ^ 2 / (n : ℝ) ≤ T) :
    let hn_r : ℝ := n
    (r₀ ≤ (1 - 1 / hn_r) * R₀) ∧
    (∀ r ∈ Set.Icc ((1 - 1 / hn_r) * R₀) R₀, r ^ 2 / (2 * hn_r) ≤ T - r ^ 2 / (2 * hn_r)) ∧
    (((1 - (r₀ / R₀) ^ n) / (1 - (1 - 1 / hn_r) ^ n)) *
        (hn_r / A_n n) * Real.log (1 / (1 - 1 / hn_r)) <
      (rexp 1 / (rexp 1 - 1)) * (hn_r / ((hn_r - 1) * A_n n))) ∧
    ((rexp 1 / (rexp 1 - 1)) * (hn_r / ((hn_r - 1) * A_n n)) ≤ 2 / (rexp 1 - 1)) ∧
    (2 / (rexp 1 - 1) < rexp 1 / (rexp 1 - 1)) := by
  intro hn_r
  have hn2 : (2 : ℝ) ≤ hn_r := by dsimp [hn_r]; exact_mod_cast hn
  have hn_pos : 0 < hn_r := by linarith
  have hR₀ : 0 < R₀ := by linarith
  have h1mn : 1 / 2 ≤ 1 - 1 / hn_r := by
    have : 1 / hn_r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hr_le : r₀ ≤ (1 - 1 / hn_r) * R₀ := by nlinarith
  have hbwd : ∀ r ∈ Set.Icc ((1 - 1 / hn_r) * R₀) R₀,
      r ^ 2 / (2 * hn_r) ≤ T - r ^ 2 / (2 * hn_r) := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1, hr_le, hr₀]
    have hr_sq : r ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
    have hdiv : r ^ 2 / hn_r ≤ R₀ ^ 2 / hn_r := div_le_div_of_nonneg_right hr_sq hn_pos.le
    have hT' : R₀ ^ 2 / hn_r ≤ T := hT
    have hhalf : r ^ 2 / (2 * hn_r) = (r ^ 2 / hn_r) / 2 := by ring
    rw [hhalf]
    linarith
  have hpow_lt : (1 - 1 / hn_r) ^ n < rexp (-1) := by
    have hlt : 1 - 1 / hn_r < rexp (-(1 / hn_r)) := by
      have hneg_ne : -(1 / hn_r) ≠ 0 := neg_ne_zero.2 (by positivity)
      have := Real.add_one_lt_exp hneg_ne
      linarith
    calc (1 - 1 / hn_r) ^ n
        < (rexp (-(1 / hn_r))) ^ n := pow_lt_pow_left₀ hlt (by linarith) (by omega)
      _ = rexp ((n : ℝ) * (-(1 / hn_r))) := (Real.exp_nat_mul _ n).symm
      _ = rexp (-1) := by congr 1; dsimp [hn_r]; field_simp
  have hdenom_gt : 1 - rexp (-1) < 1 - (1 - 1 / hn_r) ^ n := by linarith
  have he_gt1 : 1 < rexp 1 := Real.one_lt_exp_iff.mpr one_pos
  have h1me_pos : 0 < 1 - rexp (-1) := by
    rw [Real.exp_neg]
    have : (rexp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt1
    linarith
  have hrec_lt : 1 / (1 - (1 - 1 / hn_r) ^ n) < rexp 1 / (rexp 1 - 1) := by
    have heq_rec : 1 / (1 - rexp (-1)) = rexp 1 / (rexp 1 - 1) := by
      rw [Real.exp_neg]
      have he0 : rexp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he0]
    rw [← heq_rec]
    exact one_div_lt_one_div_of_lt h1me_pos hdenom_gt
  have hlog_lt : Real.log (1 / (1 - 1 / hn_r)) < 1 / (hn_r - 1) := by
    have hrew : 1 / (1 - 1 / hn_r) = 1 + 1 / (hn_r - 1) := by
      have hne1 : hn_r - 1 ≠ 0 := by linarith
      have hne2 : 1 - 1 / hn_r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [hrew]
    have hpos1 : 0 < 1 / (hn_r - 1) := by
      apply div_pos one_pos; linarith
    have hexp := Real.add_one_lt_exp hpos1.ne'
    rw [add_comm] at hexp
    exact (Real.log_lt_iff_lt_exp (by positivity)).2 hexp
  have hnum_lt1 : 1 - (r₀ / R₀) ^ n < 1 := by
    have : 0 < (r₀ / R₀) ^ n := pow_pos (div_pos hr₀ hR₀) n
    linarith
  have hnum_pos : 0 < 1 - (r₀ / R₀) ^ n := by
    have hdiv_le : r₀ / R₀ ≤ 1 / 2 := by rw [div_le_iff₀ hR₀]; linarith
    have : (r₀ / R₀) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hdiv_le n).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    linarith
  have hAn_ge_e : rexp 1 ≤ A_n n := (exp_one_le_A_n hn).2
  have hAn_pos : 0 < A_n n := A_n_pos (by omega)
  have he_gt2 : 2 < rexp 1 := by have := Real.exp_one_gt_d9; linarith
  have hlog_pos : 0 < Real.log (1 / (1 - 1 / hn_r)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    have : 0 < 1 / hn_r := by positivity
    linarith
  have hmain_lt :
      ((1 - (r₀ / R₀) ^ n) / (1 - (1 - 1 / hn_r) ^ n)) *
          (hn_r / A_n n) * Real.log (1 / (1 - 1 / hn_r)) <
        (rexp 1 / (rexp 1 - 1)) * (hn_r / ((hn_r - 1) * A_n n)) := by
    have hf1 : (1 - (r₀ / R₀) ^ n) / (1 - (1 - 1 / hn_r) ^ n) < rexp 1 / (rexp 1 - 1) := by
      calc (1 - (r₀ / R₀) ^ n) / (1 - (1 - 1 / hn_r) ^ n)
          < 1 / (1 - (1 - 1 / hn_r) ^ n) :=
            div_lt_div_of_pos_right hnum_lt1 (by linarith)
        _ < rexp 1 / (rexp 1 - 1) := hrec_lt
    have hf2 : (hn_r / A_n n) * Real.log (1 / (1 - 1 / hn_r)) <
        hn_r / ((hn_r - 1) * A_n n) := by
      calc (hn_r / A_n n) * Real.log (1 / (1 - 1 / hn_r))
          < (hn_r / A_n n) * (1 / (hn_r - 1)) :=
            mul_lt_mul_of_pos_left hlog_lt (div_pos hn_pos hAn_pos)
        _ = hn_r / ((hn_r - 1) * A_n n) := by field_simp
    rw [mul_assoc]
    refine mul_lt_mul'' hf1 hf2 ?_ (by positivity)
    exact div_nonneg hnum_pos.le (by linarith)
  refine ⟨hr_le, hbwd, hmain_lt, ?_, ?_⟩
  · -- `(e / (e - 1)) * (n / ((n - 1) * A_n)) ≤ 2 / (e - 1)` since `n / (n - 1) ≤ 2` and `e / A_n ≤ 1`
    have hn_rat : hn_r / (hn_r - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have he_rat : rexp 1 / A_n n ≤ 1 := (div_le_one hAn_pos).2 hAn_ge_e
    have hprod : (rexp 1 / A_n n) * (hn_r / (hn_r - 1)) ≤ 2 := by
      calc (rexp 1 / A_n n) * (hn_r / (hn_r - 1))
          ≤ 1 * 2 := mul_le_mul he_rat hn_rat (div_nonneg hn_pos.le (by linarith)) zero_le_one
        _ = 2 := one_mul 2
    calc (rexp 1 / (rexp 1 - 1)) * (hn_r / ((hn_r - 1) * A_n n))
        = ((rexp 1 / A_n n) * (hn_r / (hn_r - 1))) / (rexp 1 - 1) := by field_simp
      _ ≤ 2 / (rexp 1 - 1) := div_le_div_of_nonneg_right hprod (by linarith)
  · exact div_lt_div_of_pos_right he_gt2 (by linarith)

/-- Exact annular reciprocal-power integral bound on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
for `0 < a < b`, partitioning `{y | a < ‖y‖ ≤ b}` into `K` geometric sub-shells and sending `K → ∞`
proves `∫⁻_{a < ‖y‖ ≤ b} ‖y‖^{-n} dy ≤ n · ω_n · log(b / a)`. -/
theorem lintegral_annulus_norm_neg_pow_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b},
        ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) ≤
      ENNReal.ofReal ((n : ℝ) * omega_n n * Real.log (b / a)) := by
  have hn0 : 0 < n := by omega
  have ho_pos : 0 < omega_n n := omega_n_pos n
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn0⟩ 1,
    fun h => by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn0⟩) h⟩
  have hb : 0 < b := ha.trans hab
  have hba : 1 < b / a := (one_lt_div ha).2 hab
  -- Bound for every `K ≥ 1` using `K` geometric shells `r_m = a * (b / a)^(m / K)`
  have hK_bound : ∀ K : ℕ, 1 ≤ K →
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b},
          ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) ≤
        ENNReal.ofReal (omega_n n * (K : ℝ) * ((b / a) ^ ((n : ℝ) / (K : ℝ)) - 1)) := by
    intro K hK
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    let q : ℝ := (b / a) ^ (1 / (K : ℝ))
    have hq_gt1 : 1 < q := Real.one_lt_rpow hba (by positivity)
    have hq_pos : 0 < q := by positivity
    let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m =>
      {y | a * q ^ m < ‖y‖ ∧ ‖y‖ ≤ a * q ^ (m + 1)}
    have hcov : {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b} ⊆
        ⋃ m ∈ Finset.range K, S m := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := ha.trans hy.1
      -- Pick largest `m < K` with `a * q ^ m < ‖y‖` via `Finset.filter`
      have h0_mem : 0 ∈ (Finset.range K).filter (fun m => a * q ^ m < ‖y‖) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simpa using hy.1⟩
      let M_set := (Finset.range K).filter (fun m => a * q ^ m < ‖y‖)
      let m₀ := M_set.max' ⟨0, h0_mem⟩
      have hm₀_mem : m₀ ∈ M_set := Finset.max'_mem M_set ⟨0, h0_mem⟩
      simp only [M_set, Finset.mem_filter, Finset.mem_range] at hm₀_mem
      refine Set.mem_biUnion (Finset.mem_range.2 hm₀_mem.1) ⟨hm₀_mem.2, ?_⟩
      by_cases hlast : m₀ + 1 = K
      · have hqK : q ^ K = b / a := by
          dsimp [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hK_pos.ne',
            Real.rpow_one]
        calc ‖y‖ ≤ b := hy.2
          _ = a * (b / a) := by field_simp
          _ = a * q ^ K := by rw [hqK]
          _ = a * q ^ (m₀ + 1) := by rw [hlast]
      · have hm1_lt : m₀ + 1 < K := by omega
        by_contra hgt
        push_neg at hgt
        have hm1_in : m₀ + 1 ∈ M_set := Finset.mem_filter.2 ⟨Finset.mem_range.2 hm1_lt, hgt⟩
        have hle := Finset.le_max' M_set (m₀ + 1) hm1_in
        omega
    have hshell_vol : ∀ m : ℕ,
        volume (S m) = ENNReal.ofReal (omega_n n * (a * q ^ m) ^ n * (q ^ n - 1)) := by
      intro m
      have hr_lo : 0 < a * q ^ m := by positivity
      have hr_hi : 0 < a * q ^ (m + 1) := by positivity
      have hr_le : a * q ^ m ≤ a * q ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_gt1.le (Nat.le_succ m)) ha.le
      have hS_eq : S m = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (a * q ^ (m + 1)) \
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (a * q ^ m) := by
        ext y
        simp only [S, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_closedBall, dist_zero_right,
          not_le]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [hS_eq, measure_diff (Metric.closedBall_subset_closedBall hr_le)
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
      have hv : ∀ r > (0 : ℝ),
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
            ENNReal.ofReal (omega_n n * r ^ n) := by
        intro r hr
        rw [Measure.addHaar_closedBall_eq_addHaar_ball volume 0 r,
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          ← Measure.real, volume_real_ball_eq_omega_n hn0 0 hr]
      rw [hv _ hr_hi, hv _ hr_lo, ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      rw [pow_succ]
      ring
    have hmeasS_all : ∀ m : ℕ, MeasurableSet (S m) := fun m =>
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hdS : Set.PairwiseDisjoint (Finset.range K : Set ℕ) S := by
      intro m₁ _ m₂ _ hne
      refine Set.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have hm12 : a * q ^ (m₁ + 1) ≤ a * q ^ m₂ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_gt1.le (by omega)) ha.le
        linarith [hy₁.2, hy₂.1]
      · rfl
      · have hm21 : a * q ^ (m₂ + 1) ≤ a * q ^ m₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_gt1.le (by omega)) ha.le
        linarith [hy₂.2, hy₁.1]
    calc ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b},
            ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)))
        ≤ ∫⁻ y in ⋃ m ∈ Finset.range K, S m, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
          lintegral_mono_set hcov
      _ = ∑ m ∈ Finset.range K, ∫⁻ y in S m, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) :=
          lintegral_biUnion_finset hdS (fun m _ => hmeasS_all m) _
      _ ≤ ∑ m ∈ Finset.range K, ENNReal.ofReal (omega_n n * (q ^ n - 1)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hpt : ∀ y ∈ S m, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) ≤
              ENNReal.ofReal (((a * q ^ m) ^ n)⁻¹) := by
            intro y hy
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_neg (by linarith [hy.1, show 0 < a * q ^ m by positivity]),
              Real.rpow_natCast]
            exact inv_anti₀ (pow_pos (by positivity) n) (pow_le_pow_left₀ (by positivity) hy.1.le n)
          have hmeasS : MeasurableSet (S m) :=
            (measurableSet_lt measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)
          calc ∫⁻ y in S m, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)))
              ≤ ∫⁻ _y in S m, ENNReal.ofReal (((a * q ^ m) ^ n)⁻¹) :=
                setLIntegral_mono' hmeasS hpt
            _ = ENNReal.ofReal (((a * q ^ m) ^ n)⁻¹) * volume (S m) := setLIntegral_const _ _
            _ = ENNReal.ofReal (omega_n n * (q ^ n - 1)) := by
                rw [hshell_vol m, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hpos_pow : 0 < (a * q ^ m) ^ n := pow_pos (by positivity) n
                field_simp [hpos_pow.ne']
      _ = ENNReal.ofReal (omega_n n * (K : ℝ) * ((b / a) ^ ((n : ℝ) / (K : ℝ)) - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hqn_gt1 : 1 ≤ q ^ n := one_le_pow₀ hq_gt1.le
          have hqn_eq : q ^ n = (b / a) ^ ((n : ℝ) / (K : ℝ)) := by
            dsimp [q]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          rw [hqn_eq] at hqn_gt1 ⊢
          have hnn : 0 ≤ omega_n n * ((b / a) ^ ((n : ℝ) / (K : ℝ)) - 1) :=
            mul_nonneg (omega_n_pos n).le (by linarith)
          rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          congr 1; ring
  -- Pass `K → ∞` using convexity inequality `x ^ t - 1 ≤ t * x ^ t * log x` (`or exp(u) - 1`!)
  -- Even simpler: `(b / a) ^ (n / K) = exp ((n / K) * log (b / a))` and as `K → ∞` it converges!
  have htend : Tendsto
      (fun K : ℕ => ENNReal.ofReal (omega_n n * (K : ℝ) * ((b / a) ^ ((n : ℝ) / (K : ℝ)) - 1)))
      atTop (𝓝 (ENNReal.ofReal ((n : ℝ) * omega_n n * Real.log (b / a)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    let c := (n : ℝ) * Real.log (b / a)
    have hderiv : HasDerivAt (fun s : ℝ => Real.exp (c * s)) c 0 := by
      have h1 : HasDerivAt (fun s : ℝ => c * s) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      simpa using h1.exp
    have hslope : Tendsto (fun s : ℝ => s⁻¹ * (Real.exp (c * s) - 1)) (𝓝[≠] 0) (𝓝 c) := by
      have hs := hasDerivAt_iff_tendsto_slope.1 hderiv
      refine hs.congr fun s => ?_
      simp only [slope_def_field, sub_zero, mul_zero, Real.exp_zero, smul_eq_mul]
      ring
    have hinv_tend : Tendsto (fun K : ℕ => ((K : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        Filter.eventually_atTop.2 ⟨1, fun K hK => inv_ne_zero (by exact_mod_cast (by omega : K ≠ 0))⟩⟩
    have hseq := hslope.comp hinv_tend
    have hmul := hseq.const_mul (omega_n n)
    rw [show omega_n n * c = (n : ℝ) * omega_n n * Real.log (b / a) by dsimp [c]; ring] at hmul
    refine hmul.congr' (Filter.eventually_atTop.2 ⟨1, fun K hK => ?_⟩)
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have hrpow_eq : (b / a) ^ ((n : ℝ) / (K : ℝ)) = Real.exp (c * (K : ℝ)⁻¹) := by
      rw [Real.rpow_def_of_pos (div_pos hb ha)]
      congr 1; dsimp [c]; ring
    simp only [Function.comp_apply, hrpow_eq]
    field_simp [hK0]
  exact ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨1, hK_bound⟩)

/-- **Direct Sharp-Ball Star-Shaped / Annular Focal Bound `≤ e / (e - 1)` on `ℝⁿ` (`All n ≥ 1`):**
for every `n ≥ 1`, every `R₀ > 0`, every measurable domain `E ⊆ closedBall 0 R₀` containing the
outer exponential shell `A_exp = {y: ℝⁿ | e^{-1/n} R₀ < ‖y‖ ≤ R₀}`, and every Borel radius map
`r: ℝⁿ → ℝ` satisfying `r y ≥ ‖y‖` on `A_exp`, the normalized Lebesgue probability measure `μ_exp`
concentrated on `A_exp ⊆ E` satisfies `volume E * (T_r* μ_exp)(x) ≤ e / (e - 1)` for EVERY `x ∈ ℝⁿ`. -/
theorem sharp_ball_focal_bound_le_exp_div_exp_sub_one
    {n : ℕ} (hn : 1 ≤ n) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE_sub : E ⊆ Metric.closedBall 0 R₀)
    (hA_sub : {y : EuclideanSpace ℝ (Fin n) | rexp (-1 / (n : ℝ)) * R₀ < ‖y‖ ∧ ‖y‖ ≤ R₀} ⊆ E)
    (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr_ge : ∀ y, rexp (-1 / (n : ℝ)) * R₀ < ‖y‖ → ‖y‖ ≤ R₀ → ‖y‖ ≤ r y) :
    let A_exp := {y : EuclideanSpace ℝ (Fin n) | rexp (-1 / (n : ℝ)) * R₀ < ‖y‖ ∧ ‖y‖ ≤ R₀}
    let μ_exp : Measure (EuclideanSpace ℝ (Fin n)) := (volume A_exp)⁻¹ • volume.restrict A_exp
    IsProbabilityMeasure μ_exp ∧ μ_exp Eᶜ = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume E * (∫⁻ y in E,
            (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ_exp) ≤
          ENNReal.ofReal (rexp 1 / (rexp 1 - 1)) := by
  intro A_exp μ_exp
  have hn0 : 0 < n := by omega
  have ho_pos : 0 < omega_n n := omega_n_pos n
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn0⟩ 1,
    fun h => by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn0⟩) h⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
  have ha_pos : 0 < rexp (-1 / (n : ℝ)) * R₀ := by positivity
  have hneg_inv : -1 / (n : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
  have hexp_lt1 : rexp (-1 / (n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr hneg_inv
  have ha_lt_b : rexp (-1 / (n : ℝ)) * R₀ < R₀ := by
    calc rexp (-1 / (n : ℝ)) * R₀ < 1 * R₀ := mul_lt_mul_of_pos_right hexp_lt1 hR₀
      _ = R₀ := one_mul R₀
  have hA_eq : A_exp = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ \
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (rexp (-1 / (n : ℝ)) * R₀) := by
    ext y
    simp only [A_exp, Set.mem_setOf_eq, Set.mem_diff, Metric.mem_closedBall, dist_zero_right,
      not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmeasA : MeasurableSet A_exp := by
    rw [hA_eq]; exact measurableSet_closedBall.diff measurableSet_closedBall
  have hvol_ball : ∀ ρ > (0 : ℝ),
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) =
        ENNReal.ofReal (omega_n n * ρ ^ n) := by
    intro ρ hρ
    rw [Measure.addHaar_closedBall_eq_addHaar_ball volume 0 ρ,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← Measure.real, volume_real_ball_eq_omega_n hn0 0 hρ]
  have hpow_exp : (rexp (-1 / (n : ℝ)) * R₀) ^ n = rexp (-1) * R₀ ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1; field_simp
  have h1me_pos : 0 < 1 - rexp (-1) := by
    have : rexp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hvolA : volume A_exp = ENNReal.ofReal ((1 - rexp (-1)) * omega_n n * R₀ ^ n) := by
    rw [hA_eq, measure_diff (Metric.closedBall_subset_closedBall ha_lt_b.le)
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      hvol_ball R₀ hR₀, hvol_ball _ ha_pos, ← ENNReal.ofReal_sub _ (by positivity), hpow_exp]
    congr 1; ring
  have hvolA_ne0 : volume A_exp ≠ 0 := by
    rw [hvolA, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := omega_n_pos n
    positivity
  have hvolA_ne_top : volume A_exp ≠ ⊤ := by rw [hvolA]; exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure μ_exp := by
    constructor
    simp only [μ_exp, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hvolA_ne0 hvolA_ne_top]
  have hsupp : μ_exp Eᶜ = 0 := by
    simp only [μ_exp, Measure.smul_apply, Measure.restrict_apply' hmeasA, smul_eq_mul]
    have hdisj : Eᶜ ∩ A_exp = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun y hy => hy.1 (hA_sub hy.2)
    rw [hdisj, measure_empty, mul_zero]
  refine ⟨hprob, hsupp, fun x => ?_⟩
  have hvolE : volume E ≤ ENNReal.ofReal (omega_n n * R₀ ^ n) :=
    (measure_mono hE_sub).trans (hvol_ball R₀ hR₀).le
  have hint_le : ∫⁻ y in E,
        (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ_exp ≤
      (volume A_exp)⁻¹ * ENNReal.ofReal 1 := by
    have h1 : ∫⁻ y in E,
          (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x ∂μ_exp ≤
        (volume A_exp)⁻¹ * ∫⁻ y in A_exp, (volume (Metric.ball y (r y)))⁻¹ := by
      dsimp [μ_exp]
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ((setLIntegral_le_lintegral E _).trans ?_) zero_le
      refine setLIntegral_mono' hmeasA fun y hy => ?_
      calc (volume (Metric.ball y (r y)))⁻¹ * (Metric.ball y (r y)).indicator 1 x
          ≤ (volume (Metric.ball y (r y)))⁻¹ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            by_cases hx : x ∈ Metric.ball y (r y) <;> simp [hx]
        _ = (volume (Metric.ball y (r y)))⁻¹ := mul_one _
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hpt : ∀ y ∈ A_exp, (volume (Metric.ball y (r y)))⁻¹ ≤
        ENNReal.ofReal ((omega_n n)⁻¹ * ‖y‖ ^ (-(n : ℝ))) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := ha_pos.trans hy.1
      have hry_ge : ‖y‖ ≤ r y := hr_ge y hy.1 hy.2
      have hry_pos : 0 < r y := hy_pos.trans_le hry_ge
      have hvb : volume (Metric.ball y (r y)) = ENNReal.ofReal (omega_n n * (r y) ^ n) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real,
          volume_real_ball_eq_omega_n hn0 y hry_pos]
      have hpos_v : 0 < omega_n n * (r y) ^ n := mul_pos (omega_n_pos n) (pow_pos hry_pos n)
      rw [hvb, ← ENNReal.ofReal_inv_of_pos hpos_v]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_inv, Real.rpow_neg hy_pos.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hy_pos n) (pow_le_pow_left₀ hy_pos.le hry_ge n))
        (inv_nonneg.2 (omega_n_pos n).le)
    calc ∫⁻ y in A_exp, (volume (Metric.ball y (r y)))⁻¹
        ≤ ∫⁻ y in A_exp, ENNReal.ofReal ((omega_n n)⁻¹ * ‖y‖ ^ (-(n : ℝ))) :=
          setLIntegral_mono' hmeasA hpt
      _ = ENNReal.ofReal ((omega_n n)⁻¹) * ∫⁻ y in A_exp, ENNReal.ofReal (‖y‖ ^ (-(n : ℝ))) := by
          have hpow_eq : ∀ y : EuclideanSpace ℝ (Fin n),
              ‖y‖ ^ (-(n : ℝ)) = (‖y‖ ^ n)⁻¹ := fun y => by
            rw [Real.rpow_neg (norm_nonneg y), Real.rpow_natCast]
          have hmeas_p : Measurable (fun y : EuclideanSpace ℝ (Fin n) =>
              ENNReal.ofReal (‖y‖ ^ (-(n : ℝ)))) := by
            simp_rw [hpow_eq]
            exact ENNReal.measurable_ofReal.comp ((continuous_norm.measurable.pow_const n).inv)
          rw [lintegral_congr fun y => ENNReal.ofReal_mul (inv_nonneg.2 ho_pos.le)]
          exact lintegral_const_mul _ hmeas_p
      _ ≤ ENNReal.ofReal ((omega_n n)⁻¹) *
            ENNReal.ofReal ((n : ℝ) * omega_n n * Real.log (R₀ / (rexp (-1 / (n : ℝ)) * R₀))) :=
          mul_le_mul_of_nonneg_left (lintegral_annulus_norm_neg_pow_le hn ha_pos ha_lt_b) zero_le
      _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 (omega_n_pos n).le)]
          congr 1
          have hdiv : R₀ / (rexp (-1 / (n : ℝ)) * R₀) = rexp (1 / (n : ℝ)) := by
            calc R₀ / (rexp (-1 / (n : ℝ)) * R₀)
                = (rexp (-1 / (n : ℝ)))⁻¹ := by field_simp
              _ = rexp (1 / (n : ℝ)) := by rw [← Real.exp_neg]; congr 1; ring
          rw [hdiv, Real.log_exp]
          have ho : omega_n n ≠ 0 := (omega_n_pos n).ne'
          field_simp [ho, hn_pos.ne']
  calc volume E * _
      ≤ ENNReal.ofReal (omega_n n * R₀ ^ n) * ((volume A_exp)⁻¹ * ENNReal.ofReal 1) :=
        mul_le_mul hvolE hint_le zero_le zero_le
    _ = ENNReal.ofReal (rexp 1 / (rexp 1 - 1)) := by
        rw [ENNReal.ofReal_one, mul_one, hvolA,
          ← ENNReal.ofReal_inv_of_pos (mul_pos (mul_pos h1me_pos (omega_n_pos n)) (pow_pos hR₀ n)),
          ← ENNReal.ofReal_mul (mul_nonneg (omega_n_pos n).le (pow_nonneg hR₀.le n))]
        congr 1
        have ho : omega_n n ≠ 0 := (omega_n_pos n).ne'
        have hR : R₀ ^ n ≠ 0 := (pow_pos hR₀ n).ne'
        rw [Real.exp_neg]
        field_simp [ho, hR]

/-! ## 4. Euclidean Tangent-Ball Sector Enclosure `≤ 2 ω_n ρⁿ` and Radial `≤ 4` Bound -/

/-- Radially star-convex hull `D_{t, ρ}` around the sphere `‖z‖ = t` of `Metric.ball (t • e₁) ρ`. -/
def tangentBallSectorHull {n : ℕ} (e₁ : EuclideanSpace ℝ (Fin n)) (t ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
    ∃ s : ℝ, 0 ≤ s ∧ z = s • u ∧
    ∃ τ : ℝ, 0 ≤ τ ∧ ‖τ • u - t • e₁‖ < ρ ∧ min t τ ≤ s ∧ s ≤ max t τ}

/-- Pure real-algebraic helper for the inner tangent-ball sector enclosure:
if `0 < ρ < t`, `0 ≤ τ ≤ s < t`, and `τ² - 2 τ t u₁ + t² < ρ²`, then setting `c = √(t² - ρ²)`,
we have `s² - 2 s c u₁ + c² < ρ²`. -/
private theorem tangent_ball_inner_quadratic_lt {t ρ τ s u₁ : ℝ}
    (hρ : 0 < ρ) (hρt : ρ < t) (hτ0 : 0 ≤ τ) (hτs : τ ≤ s) (hst : s < t)
    (hquad : τ ^ 2 - 2 * τ * t * u₁ + t ^ 2 < ρ ^ 2) :
    let c := Real.sqrt (t ^ 2 - ρ ^ 2)
    s ^ 2 - 2 * s * c * u₁ + c ^ 2 < ρ ^ 2 := by
  intro c
  have ht : 0 < t := hρ.trans hρt
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc_sq : c ^ 2 = t ^ 2 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hqτ : τ ^ 2 - 2 * τ * t * u₁ + c ^ 2 < 0 := by linarith
  have htu_gt_c : c < t * u₁ := by
    have hτ_pos : 0 < τ := by
      rcases hτ0.eq_or_lt with rfl | hpos
      · exfalso; nlinarith [hc_pos]
      · exact hpos
    have htu_pos : 0 < t * u₁ := by nlinarith [sq_nonneg τ, sq_nonneg c]
    nlinarith [sq_nonneg (τ - c)]
  have hc_lt_t : c < t := by nlinarith
  have hp_t : t ^ 2 - 2 * t * c * u₁ + c ^ 2 - ρ ^ 2 < 0 := by nlinarith
  have hdisc_pos : 0 < (t * u₁) ^ 2 - c ^ 2 := by nlinarith [sq_nonneg (τ - t * u₁)]
  set w : ℝ := Real.sqrt ((t * u₁) ^ 2 - c ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.2 hdisc_pos
  have hw_sq : w ^ 2 = (t * u₁) ^ 2 - c ^ 2 := Real.sq_sqrt hdisc_pos.le
  set τm : ℝ := t * u₁ - w
  have hprod : τm * (t * u₁ + w) = c ^ 2 := by
    calc τm * (t * u₁ + w) = (t * u₁ - w) * (t * u₁ + w) := rfl
      _ = (t * u₁) ^ 2 - w ^ 2 := by ring
      _ = c ^ 2 := by rw [hw_sq]; ring
  have hτm_lt_τ : τm < τ := by
    have hsq_lt : (τ - t * u₁) ^ 2 < w ^ 2 := by nlinarith
    have habs := abs_lt_of_sq_lt_sq' hsq_lt hw_pos.le
    linarith [habs.1]
  have hτm_pos : 0 < τm := by
    have hpos_prod : 0 < τm * (t * u₁ + w) := by rw [hprod]; positivity
    exact (mul_pos_iff_of_pos_right (show 0 < t * u₁ + w by linarith)).1 hpos_prod
  have hτm_lt_c : τm < c := by nlinarith
  have hq_τm : τm ^ 2 + c ^ 2 = 2 * τm * t * u₁ := by
    calc τm ^ 2 + c ^ 2 = (t * u₁ - w) ^ 2 + ((t * u₁) ^ 2 - w ^ 2) := by
          dsimp [τm]; rw [hw_sq]; ring
      _ = 2 * (t * u₁ - w) * t * u₁ := by ring
  have hp_τm : τm ^ 2 - 2 * τm * c * u₁ + c ^ 2 - ρ ^ 2 < 0 := by
    have h1 : 2 * τm * c * u₁ = (c / t) * (2 * τm * t * u₁) := by field_simp
    rw [h1, ← hq_τm]
    have h2 : τm ^ 2 - (c / t) * (τm ^ 2 + c ^ 2) + c ^ 2 - ρ ^ 2 =
        ((t - c) / t) * (τm ^ 2 + c ^ 2) - (t ^ 2 - c ^ 2) := by
      rw [hc_sq]; field_simp; ring
    rw [h2]
    have hsq_c : τm ^ 2 + c ^ 2 < 2 * c ^ 2 := by nlinarith
    have hmul_lt : ((t - c) / t) * (τm ^ 2 + c ^ 2) < ((t - c) / t) * (2 * c ^ 2) :=
      mul_lt_mul_of_pos_left hsq_c (div_pos (by linarith) ht)
    have hident : ((t - c) / t) * (2 * c ^ 2) - (t ^ 2 - c ^ 2) =
        -((t - c) ^ 2 * (t + 2 * c)) / t := by field_simp; ring
    have hneg_rhs : -((t - c) ^ 2 * (t + 2 * c)) / t < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos (sub_pos.2 hc_lt_t)]) ht
    linarith
  have hs_gt_τm : τm < s := hτm_lt_τ.trans_le hτs
  set θ : ℝ := (s - τm) / (t - τm)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hs_comb : s = (1 - θ) * τm + θ * t := by
    dsimp [θ]; field_simp [show t - τm ≠ 0 by linarith]; ring
  have hid : s ^ 2 - 2 * s * c * u₁ + c ^ 2 - ρ ^ 2 =
      (1 - θ) * (τm ^ 2 - 2 * τm * c * u₁ + c ^ 2 - ρ ^ 2) +
      θ * (t ^ 2 - 2 * t * c * u₁ + c ^ 2 - ρ ^ 2) -
      θ * (1 - θ) * (t - τm) ^ 2 := by
    rw [hs_comb]; ring
  have h3 : 0 < θ * (1 - θ) * (t - τm) ^ 2 :=
    mul_pos (mul_pos hθ0 (sub_pos.2 hθ1)) (sq_pos_of_pos (sub_pos.2 (hs_gt_τm.trans hst)))
  linarith [hid, mul_neg_of_pos_of_neg (sub_pos.2 hθ1) hp_τm, mul_neg_of_pos_of_neg hθ0 hp_t]

/-- **Exact Euclidean Tangent-Ball Sector Enclosure (`All n ≥ 1`):**
For every `n ≥ 1`, every unit vector `e₁ ∈ ℝⁿ` (`‖e₁‖ = 1`), and all `t > 0`, `ρ > 0`:
1. `Metric.ball (t • e₁) ρ ⊆ tangentBallSectorHull e₁ t ρ`, and
2. `volume (tangentBallSectorHull e₁ t ρ) ≤ 2 * volume (Metric.ball (0: EuclideanSpace ℝ (Fin n)) ρ)`. -/
theorem tangent_ball_sector_enclosure {n : ℕ} (hn : 1 ≤ n)
    (e₁ : EuclideanSpace ℝ (Fin n)) (he₁ : ‖e₁‖ = 1) {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    Metric.ball (t • e₁) ρ ⊆ tangentBallSectorHull e₁ t ρ ∧
      volume (tangentBallSectorHull e₁ t ρ) ≤
        2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h
    simp at this
  constructor
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨e₁, he₁, 0, le_rfl, (zero_smul ℝ e₁).symm, 0, le_rfl, ?_, ?_, ?_⟩
      · simpa using hz
      · exact min_le_right t 0
      · exact le_max_of_le_left ht.le
    · refine ⟨(‖z‖⁻¹) • z, ?_, ‖z‖, norm_nonneg z, ?_, ‖z‖, norm_nonneg z, ?_,
          min_le_right t ‖z‖, le_max_right t ‖z‖⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]
        simpa [Metric.mem_ball, dist_eq_norm] using hz
  · -- Partition `D_{t, ρ}` into `Metric.ball (t • e₁) ρ ∪ Metric.sphere 0 t ∪ innerBall`
    let innerBall : Set (EuclideanSpace ℝ (Fin n)) :=
      if ρ < t then Metric.ball (Real.sqrt (t ^ 2 - ρ ^ 2) • e₁) ρ
      else Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ
    have hsub : tangentBallSectorHull e₁ t ρ ⊆
        Metric.ball (t • e₁) ρ ∪ Metric.sphere 0 t ∪ innerBall := by
      rintro z ⟨u, hu, s, hs0, rfl, τ, hτ0, hτρ, hs_min, hs_max⟩
      rcases lt_trichotomy s t with hst | rfl | hts
      · -- Inner piece `s < t`: so `τ ≤ s < t`
        have hτs : τ ≤ s := by
          rcases le_total t τ with h1 | h1
          · rw [min_eq_left h1] at hs_min; linarith
          · rw [min_eq_right h1] at hs_min; exact hs_min
        by_cases hρt : ρ < t
        · right
          dsimp [innerBall]
          rw [if_pos hρt, Metric.mem_ball, dist_eq_norm]
          set c : ℝ := Real.sqrt (t ^ 2 - ρ ^ 2)
          have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
          have hnorm_τ : ‖τ • u - t • e₁‖ ^ 2 < ρ ^ 2 :=
            pow_lt_pow_left₀ hτρ (norm_nonneg _) (by norm_num)
          have hexp_τ : ‖τ • u - t • e₁‖ ^ 2 = τ ^ 2 - 2 * τ * t * ⟪u, e₁⟫_ℝ + t ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, norm_smul, hu, he₁, Real.norm_of_nonneg hτ0,
              Real.norm_of_nonneg ht.le, mul_one, mul_one, real_inner_smul_left,
              real_inner_smul_right]
            ring
          have hexp_s : ‖s • u - c • e₁‖ ^ 2 = s ^ 2 - 2 * s * c * ⟪u, e₁⟫_ℝ + c ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, norm_smul, hu, he₁, Real.norm_of_nonneg hs0,
              Real.norm_of_nonneg hc_nonneg, mul_one, mul_one, real_inner_smul_left,
              real_inner_smul_right]
            ring
          have hsq_lt : ‖s • u - c • e₁‖ ^ 2 < ρ ^ 2 := by
            rw [hexp_s]
            exact tangent_ball_inner_quadratic_lt hρ hρt hτ0 hτs hst (by linarith)
          exact lt_of_pow_lt_pow_left₀ 2 hρ.le hsq_lt
        · right
          dsimp [innerBall]
          rw [if_neg hρt, Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one,
            Real.norm_of_nonneg hs0]
          linarith
      · -- Sphere `s = t`
        left; right
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, hu, Real.norm_of_nonneg ht.le]
      · -- Outer piece `t < s`: so `t < s ≤ τ`, and `q(s) ≤ q(τ) < ρ²`
        left; left
        rw [Metric.mem_ball, dist_eq_norm]
        have hsτ : s ≤ τ := by
          cases max_choice t τ with
          | inl h1 => rw [h1] at hs_max; linarith
          | inr h2 => rwa [h2] at hs_max
        have hu1_le : ⟪u, e₁⟫_ℝ ≤ 1 :=
          (real_inner_le_norm u e₁).trans (by rw [hu, he₁, mul_one])
        have hexp_s : ‖s • u - t • e₁‖ ^ 2 = s ^ 2 - 2 * s * t * ⟪u, e₁⟫_ℝ + t ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, hu, he₁, Real.norm_of_nonneg hs0,
            Real.norm_of_nonneg ht.le, mul_one, mul_one, real_inner_smul_left,
            real_inner_smul_right]
          ring
        have hexp_τ : ‖τ • u - t • e₁‖ ^ 2 = τ ^ 2 - 2 * τ * t * ⟪u, e₁⟫_ℝ + t ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, hu, he₁, Real.norm_of_nonneg hτ0,
            Real.norm_of_nonneg ht.le, mul_one, mul_one, real_inner_smul_left,
            real_inner_smul_right]
          ring
        have hdiff_nonneg : 0 ≤ (τ ^ 2 - 2 * τ * t * ⟪u, e₁⟫_ℝ) -
            (s ^ 2 - 2 * s * t * ⟪u, e₁⟫_ℝ) := by
          have hfac : (τ ^ 2 - 2 * τ * t * ⟪u, e₁⟫_ℝ) - (s ^ 2 - 2 * s * t * ⟪u, e₁⟫_ℝ) =
              (τ - s) * (τ + s - 2 * t * ⟪u, e₁⟫_ℝ) := by ring
          rw [hfac]
          have htu : t * ⟪u, e₁⟫_ℝ ≤ t := by
            simpa using mul_le_mul_of_nonneg_left hu1_le ht.le
          exact mul_nonneg (by linarith) (by linarith)
        have hτ_sq : ‖τ • u - t • e₁‖ ^ 2 < ρ ^ 2 :=
          pow_lt_pow_left₀ hτρ (norm_nonneg _) (by norm_num)
        exact lt_of_pow_lt_pow_left₀ 2 hρ.le (by linarith)
    have hvol_sph : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) t) = 0 :=
      Measure.addHaar_sphere volume 0 t
    have hvol_outer : volume (Metric.ball (t • e₁) ρ) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
      Measure.addHaar_ball_center volume (t • e₁) ρ
    have hvol_inner : volume innerBall =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
      dsimp [innerBall]
      split_ifs with h
      · exact Measure.addHaar_ball_center volume _ ρ
      · rfl
    calc volume (tangentBallSectorHull e₁ t ρ)
        ≤ volume (Metric.ball (t • e₁) ρ ∪
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) t ∪ innerBall) := measure_mono hsub
      _ ≤ volume (Metric.ball (t • e₁) ρ ∪
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) t) + volume innerBall :=
          measure_union_le _ _
      _ ≤ (volume (Metric.ball (t • e₁) ρ) +
            volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) t)) + volume innerBall :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
          rw [hvol_sph, add_zero, hvol_outer, hvol_inner, two_mul]

/-- **1D Two-Chain Closed-Interval Covering Lemma (`Multiplicity ≤ 2`):**
every finite family `{[a_i, b_i]}_{i ∈ I}` (`a_i ≤ b_i`) of closed intervals in `ℝ` admits two
subfamilies `J₀, J₁ ⊆ I` of pairwise-disjoint closed intervals whose union `⋃ i ∈ J₀ ∪ J₁, [a_i, b_i]`
equals the full union `⋃ i ∈ I, [a_i, b_i]`. Consequently, for **every** Borel measure `μ` on `ℝ`,
`μ (⋃ i ∈ I, Icc (a i) (b i)) ≤ ∑ i ∈ J₀, μ (Icc (a i) (b i)) + ∑ i ∈ J₁, μ (Icc (a i) (b i))`,
and if `∀ i ∈ I, α * m (Icc (a i) (b i)) ≤ ν (Icc (a i) (b i))`, then
`α * m (⋃ i ∈ I, Icc (a i) (b i)) ≤ 2 * ν univ`. -/
theorem finite_closed_interval_two_chain_weak_bound
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (m ν : Measure ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hdens : ∀ i ∈ I, ENNReal.ofReal α * m (Set.Icc (a i) (b i)) ≤ ν (Set.Icc (a i) (b i))) :
    ENNReal.ofReal α * m (⋃ i ∈ I, Set.Icc (a i) (b i)) ≤ 2 * ν Set.univ := by
  -- Prove by strong induction on `I.card` that there exist `J₀, J₁ ⊆ I`, each pairwise disjoint,
  -- covering `⋃ i ∈ I, Icc (a i) (b i)`!
  suffices hchain : ∀ (n : ℕ) (S : Finset ι), S.card = n → (∀ i ∈ S, a i ≤ b i) →
      ∃ J₀ J₁ : Finset ι, J₀ ⊆ S ∧ J₁ ⊆ S ∧
        (Set.PairwiseDisjoint (J₀ : Set ι) fun i => Set.Icc (a i) (b i)) ∧
        (Set.PairwiseDisjoint (J₁ : Set ι) fun i => Set.Icc (a i) (b i)) ∧
        (⋃ i ∈ S, Set.Icc (a i) (b i)) ⊆
          (⋃ i ∈ J₀ ∪ J₁, Set.Icc (a i) (b i)) by
    obtain ⟨J₀, J₁, hJ₀S, hJ₁S, hdisj₀, hdisj₁, hcov⟩ := hchain I.card I rfl hab
    have hsum_le : ∀ J : Finset ι, J ⊆ I →
        (Set.PairwiseDisjoint (J : Set ι) fun i => Set.Icc (a i) (b i)) →
        ENNReal.ofReal α * m (⋃ i ∈ J, Set.Icc (a i) (b i)) ≤ ν Set.univ := by
      intro J hJI hdisj
      calc ENNReal.ofReal α * m (⋃ i ∈ J, Set.Icc (a i) (b i))
          ≤ ENNReal.ofReal α * ∑ i ∈ J, m (Set.Icc (a i) (b i)) :=
            mul_le_mul_of_nonneg_left (measure_biUnion_finset_le J _) zero_le
        _ = ∑ i ∈ J, ENNReal.ofReal α * m (Set.Icc (a i) (b i)) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ J, ν (Set.Icc (a i) (b i)) := Finset.sum_le_sum fun i hi => hdens i (hJI hi)
        _ = ν (⋃ i ∈ J, Set.Icc (a i) (b i)) :=
            (measure_biUnion_finset hdisj fun _ _ => measurableSet_Icc).symm
        _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    calc ENNReal.ofReal α * m (⋃ i ∈ I, Set.Icc (a i) (b i))
        ≤ ENNReal.ofReal α * m ((⋃ i ∈ J₀, Set.Icc (a i) (b i)) ∪
            (⋃ i ∈ J₁, Set.Icc (a i) (b i))) := by
          refine mul_le_mul_of_nonneg_left (measure_mono (hcov.trans ?_)) zero_le
          intro x hx
          rcases Set.mem_iUnion₂.1 hx with ⟨i, hi, hxi⟩
          rcases Finset.mem_union.1 hi with hi₀ | hi₁
          · exact Or.inl (Set.mem_biUnion hi₀ hxi)
          · exact Or.inr (Set.mem_biUnion hi₁ hxi)
      _ ≤ ENNReal.ofReal α * (m (⋃ i ∈ J₀, Set.Icc (a i) (b i)) +
            m (⋃ i ∈ J₁, Set.Icc (a i) (b i))) :=
          mul_le_mul_of_nonneg_left (measure_union_le _ _) zero_le
      _ = ENNReal.ofReal α * m (⋃ i ∈ J₀, Set.Icc (a i) (b i)) +
            ENNReal.ofReal α * m (⋃ i ∈ J₁, Set.Icc (a i) (b i)) := mul_add _ _ _
      _ ≤ ν Set.univ + ν Set.univ := add_le_add (hsum_le J₀ hJ₀S hdisj₀) (hsum_le J₁ hJ₁S hdisj₁)
      _ = 2 * ν Set.univ := (two_mul _).symm
  -- Strong induction on `n = S.card`:
  intro k
  refine Nat.strong_induction_on k fun k ih => ?_
  · intro S hcard habS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, ∅, Subset.rfl, Subset.rfl, by simp, by simp, Subset.rfl⟩
    -- Pick `i₁ ∈ S` minimizing left endpoint `a i₁`
    obtain ⟨i₁, hi₁S, hi₁_min⟩ := S.exists_min_image a hSne
    clear hdens hα m ν hab I
    by_cases hM : (S.filter (fun j => a j ≤ b i₁ ∧ b i₁ < b j)).Nonempty
    · obtain ⟨i₂, hi₂M, hi₂_max⟩ :=
        (S.filter (fun j => a j ≤ b i₁ ∧ b i₁ < b j)).exists_max_image b hM
      obtain ⟨hi₂S, hai₂_le, hbi₁_lt⟩ := Finset.mem_filter.1 hi₂M
      let S' : Finset ι := insert i₂ (S.filter (fun j => b i₁ < a j))
      have hS'_sub : S' ⊆ S := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjf
        · exact hi₂S
        · exact (Finset.mem_filter.1 hjf).1
      have hi₁_not_S' : i₁ ∉ S' := by
        intro hmem
        rcases Finset.mem_insert.1 hmem with heq | hjf
        · subst heq; exact lt_irrefl _ hbi₁_lt
        · exact not_lt.2 (habS i₁ hi₁S) (Finset.mem_filter.1 hjf).2
      have hS'_lt : S'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hS'_sub |>.2 ⟨i₁, hi₁S, hi₁_not_S'⟩)
      obtain ⟨K₀, K₁, hK₀, hK₁, hdK₀, hdK₁, hcov'⟩ :=
        ih S'.card hS'_lt S' rfl (fun j hj => habS j (hS'_sub hj))
      -- Swap `K₀, K₁` if needed so if `i₂ ∈ K₀ ∪ K₁`, put `i₂` in the first slot and erase from second
      by_cases hi₂K₀ : i₂ ∈ K₀
      · let J₁ : Finset ι := insert i₁ (K₁.erase i₂)
        refine ⟨K₀, J₁, hK₀.trans hS'_sub, ?_, hdK₀, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj'
          · exact hi₁S
          · exact hS'_sub (hK₁ (Finset.mem_of_mem_erase hj'))
        · -- Pairwise disjointness of `insert i₁ (K₁.erase i₂)`
          have hd_er : Set.PairwiseDisjoint ((K₁.erase i₂ : Finset ι) : Set ι)
              (fun j => Set.Icc (a j) (b j)) :=
            hdK₁.subset (by intro j hj; exact Finset.mem_of_mem_erase hj)
          rw [Finset.coe_insert]
          refine hd_er.insert fun j hj _ => ?_
          have hj_ne_i₂ : j ≠ i₂ := (Finset.mem_erase.1 hj).1
          have hjS' : j ∈ S' := hK₁ (Finset.mem_erase.1 hj).2
          have hj_gt : b i₁ < a j := by
            rcases Finset.mem_insert.1 hjS' with heq | hjf
            · exact absurd heq hj_ne_i₂
            · exact (Finset.mem_filter.1 hjf).2
          exact Set.disjoint_left.2 fun x hx₁ hxj => by linarith [hx₁.2, hxj.1]
        · -- Coverage
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨j, hjS, hxj⟩ := hx
          have haj_ge : a i₁ ≤ a j := hi₁_min j hjS
          by_cases h1 : b i₁ < a j
          · have hjS' : j ∈ S' := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hjS, h1⟩)
            have hx_cov := hcov' (Set.mem_biUnion hjS' hxj)
            simp only [Finset.mem_union, Set.mem_iUnion] at hx_cov ⊢
            rcases hx_cov with ⟨m, hm₀ | hm₁, hxm⟩
            · exact ⟨m, Or.inl hm₀, hxm⟩
            · by_cases hmi₂ : m = i₂
              · rw [hmi₂] at hxm; exact ⟨i₂, Or.inl hi₂K₀, hxm⟩
              · exact ⟨m, Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hmi₂, hm₁⟩)), hxm⟩
          · push_neg at h1
            by_cases h2 : b j ≤ b i₁
            · simp only [Finset.mem_union, Set.mem_iUnion]
              exact ⟨i₁, Or.inr (Finset.mem_insert_self _ _), ⟨haj_ge.trans hxj.1, hxj.2.trans h2⟩⟩
            · push_neg at h2
              have hjM : j ∈ S.filter (fun m => a m ≤ b i₁ ∧ b i₁ < b m) :=
                Finset.mem_filter.2 ⟨hjS, h1, h2⟩
              have hbj_le : b j ≤ b i₂ := hi₂_max j hjM
              by_cases hxi₁ : x ≤ b i₁
              · simp only [Finset.mem_union, Set.mem_iUnion]
                exact ⟨i₁, Or.inr (Finset.mem_insert_self _ _), ⟨haj_ge.trans hxj.1, hxi₁⟩⟩
              · push_neg at hxi₁
                have hxi₂ : x ∈ Set.Icc (a i₂) (b i₂) := ⟨hai₂_le.trans hxi₁.le, hxj.2.trans hbj_le⟩
                simp only [Finset.mem_union, Set.mem_iUnion]
                exact ⟨i₂, Or.inl hi₂K₀, hxi₂⟩
      · -- `i₂ ∉ K₀`: so `K₀ ⊆ S.filter (fun j => b i₁ < a j)`, hence `insert i₁ K₀` is pairwise disjoint!
        let J₀ : Finset ι := insert i₁ K₀
        refine ⟨J₀, K₁, ?_, hK₁.trans hS'_sub, ?_, hdK₁, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj₀
          · exact hi₁S
          · exact hS'_sub (hK₀ hj₀)
        · rw [Finset.coe_insert]
          refine hdK₀.insert fun j hj _ => ?_
          have hj_ne_i₂ : j ≠ i₂ := fun heq => hi₂K₀ (heq ▸ hj)
          have hjS' : j ∈ S' := hK₀ hj
          have hj_gt : b i₁ < a j := by
            rcases Finset.mem_insert.1 hjS' with heq | hjf
            · exact absurd heq hj_ne_i₂
            · exact (Finset.mem_filter.1 hjf).2
          exact Set.disjoint_left.2 fun x hx₁ hxj => by linarith [hx₁.2, hxj.1]
        · intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨j, hjS, hxj⟩ := hx
          have haj_ge : a i₁ ≤ a j := hi₁_min j hjS
          by_cases h1 : b i₁ < a j
          · have hjS' : j ∈ S' := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hjS, h1⟩)
            have hx_cov := hcov' (Set.mem_biUnion hjS' hxj)
            simp only [Finset.mem_union, Set.mem_iUnion] at hx_cov ⊢
            rcases hx_cov with ⟨m, hm₀ | hm₁, hxm⟩
            · exact ⟨m, Or.inl (Finset.mem_insert_of_mem hm₀), hxm⟩
            · exact ⟨m, Or.inr hm₁, hxm⟩
          · push_neg at h1
            by_cases h2 : b j ≤ b i₁
            · simp only [Finset.mem_union, Set.mem_iUnion]
              exact ⟨i₁, Or.inl (Finset.mem_insert_self _ _), ⟨haj_ge.trans hxj.1, hxj.2.trans h2⟩⟩
            · push_neg at h2
              have hjM : j ∈ S.filter (fun m => a m ≤ b i₁ ∧ b i₁ < b m) :=
                Finset.mem_filter.2 ⟨hjS, h1, h2⟩
              have hbj_le : b j ≤ b i₂ := hi₂_max j hjM
              by_cases hxi₁ : x ≤ b i₁
              · simp only [Finset.mem_union, Set.mem_iUnion]
                exact ⟨i₁, Or.inl (Finset.mem_insert_self _ _), ⟨haj_ge.trans hxj.1, hxi₁⟩⟩
              · push_neg at hxi₁
                have hxi₂ : x ∈ Set.Icc (a i₂) (b i₂) := ⟨hai₂_le.trans hxi₁.le, hxj.2.trans hbj_le⟩
                have hi₂S' : i₂ ∈ S' := Finset.mem_insert_self _ _
                have hx_cov := hcov' (Set.mem_biUnion hi₂S' hxi₂)
                simp only [Finset.mem_union, Set.mem_iUnion] at hx_cov ⊢
                rcases hx_cov with ⟨m, hm₀ | hm₁, hxm⟩
                · exact ⟨m, Or.inl (Finset.mem_insert_of_mem hm₀), hxm⟩
                · exact ⟨m, Or.inr hm₁, hxm⟩
    · -- `M = ∅`: every `j ∈ S` either lies in `[a i₁, b i₁]` or satisfies `b i₁ < a j`
      rw [Finset.not_nonempty_iff_eq_empty] at hM
      let S' : Finset ι := S.filter (fun j => b i₁ < a j)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hi₁_not_S' : i₁ ∉ S' := by simp [S', not_lt.2 (habS i₁ hi₁S)]
      have hS'_lt : S'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hS'_sub |>.2 ⟨i₁, hi₁S, hi₁_not_S'⟩)
      obtain ⟨K₀, K₁, hK₀, hK₁, hdK₀, hdK₁, hcov'⟩ :=
        ih S'.card hS'_lt S' rfl (fun j hj => habS j (hS'_sub hj))
      refine ⟨insert i₁ K₀, K₁, ?_, hK₁.trans hS'_sub, ?_, hdK₁, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj₀
        · exact hi₁S
        · exact hS'_sub (hK₀ hj₀)
      · rw [Finset.coe_insert]
        refine hdK₀.insert fun j hj _ => ?_
        have hj_gt : b i₁ < a j := (Finset.mem_filter.1 (hK₀ hj)).2
        exact Set.disjoint_left.2 fun x hx₁ hxj => by linarith [hx₁.2, hxj.1]
      · intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨j, hjS, hxj⟩ := hx
        have haj_ge : a i₁ ≤ a j := hi₁_min j hjS
        by_cases h1 : b i₁ < a j
        · have hjS' : j ∈ S' := Finset.mem_filter.2 ⟨hjS, h1⟩
          have hx_cov := hcov' (Set.mem_biUnion hjS' hxj)
          simp only [Finset.mem_union, Set.mem_iUnion] at hx_cov ⊢
          rcases hx_cov with ⟨m, hm₀ | hm₁, hxm⟩
          · exact ⟨m, Or.inl (Finset.mem_insert_of_mem hm₀), hxm⟩
          · exact ⟨m, Or.inr hm₁, hxm⟩
        · push_neg at h1
          have h2 : b j ≤ b i₁ := by
            by_contra hgt
            push_neg at hgt
            have : j ∈ S.filter (fun m => a m ≤ b i₁ ∧ b i₁ < b m) :=
              Finset.mem_filter.2 ⟨hjS, h1, hgt⟩
            rw [hM] at this
            exact Finset.notMem_empty j this
          simp only [Finset.mem_union, Set.mem_iUnion]
          exact ⟨i₁, Or.inl (Finset.mem_insert_self _ _), ⟨haj_ge.trans hxj.1, hxj.2.trans h2⟩⟩

/-- **Radial `≤ 4` Weak-Type `(1, 1)` Synthesis (`Menárguez & Soria 1992`):**
Combining the factor-`2` Euclidean tangent-ball sector enclosure (`α / 2` radial-interval witness)
with the 1D two-chain interval covering bound (`≤ 2`) proves `α · m_rad(⋃_i [a_i, b_i]) ≤ 4 · ν(ℝ)`
across all dimensions `n ≥ 1`. -/
theorem radial_maximal_weak_bound_le_four
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (m_rad ν_rad : Measure ℝ) {α : ℝ} (hα : 0 < α)
    (hsector_transfer : ∀ i ∈ I,
      ENNReal.ofReal (α / 2) * m_rad (Set.Icc (a i) (b i)) ≤ ν_rad (Set.Icc (a i) (b i))) :
    ENNReal.ofReal α * m_rad (⋃ i ∈ I, Set.Icc (a i) (b i)) ≤ 4 * ν_rad Set.univ := by
  have h2 := finite_closed_interval_two_chain_weak_bound I a b hab m_rad ν_rad (by positivity)
    hsector_transfer
  calc ENNReal.ofReal α * m_rad (⋃ i ∈ I, Set.Icc (a i) (b i))
      = 2 * (ENNReal.ofReal (α / 2) * m_rad (⋃ i ∈ I, Set.Icc (a i) (b i))) := by
        rw [← mul_assoc]
        congr 1
        have h2eq : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [h2eq, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ 2 * (2 * ν_rad Set.univ) := mul_le_mul_of_nonneg_left h2 zero_le
    _ = 4 * ν_rad Set.univ := by rw [← mul_assoc]; norm_num

end EuclideanMaximal
