import KernelBounds
import BoundaryDistance
import OppositeKernel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Schwinger Integral Representation and Cone Lower Bound for the `n`-Polydisc Szegő Kernel

For `n ≥ 2` and `x = (x_0, ..., x_{n-1}) ∈ 𝔻^n`, the topological-boundary Szegő kernel
(cf. Knopf, *Illinois J. Math.* **35** (1991), Lemma 2.1, pp. 332–333) is
`S_n(x) = (1 / (2 π^n)) ∑_{j ∈ ℕ^n} (∏_i (j_i + 1)) / (∑_i (j_i + 1)) ∏_i x_i^{j_i}`.

This module establishes unconditionally in Lean 4:
1. Agreement between `szegoSeries` and `PolydiscKernel.kernel`;
2. The exact Schwinger integral representation
   `2 π^n S_n(x) = ∫_0^1 t^{n-1} / (∏_i (1 - t x_i)^2) dt`;
3. The integration-by-parts decomposition separating the leading corner pole
   `1 / (x_0 (1 - x_0) ∏_{k ≠ 0} (1 - x_k)^2)` from the `t`-remainder integral;
4. The explicit `n`-dimensional cone lower bound (`Lemma 1.4`)
   `‖S_n(x)‖ ≥ γ_n / (θ ∏_{k ≠ 0} s_k^2)` with closed-form constants `M_n, θ_n, γ_n`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ComplexConjugate ENNReal Interval BigOperators

namespace PolydiscSharp
set_option maxHeartbeats 800000
open PolydiscMoments PolydiscKernel

/-- Single-variable geometric derivative factor `(m + 1) z^m`. -/
def geomDerivTerm (z : ℂ) (m : ℕ) : ℂ := ((m : ℂ) + 1) * z ^ m

theorem norm_geomDerivTerm (z : ℂ) (m : ℕ) :
    ‖geomDerivTerm z m‖ = ((m : ℝ) + 1) * ‖z‖ ^ m := by
  unfold geomDerivTerm
  rw [norm_mul, norm_pow, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
  push_cast
  ring

theorem hasSum_geomDerivTerm {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (geomDerivTerm z) (1 / (1 - z) ^ 2) := by
  unfold geomDerivTerm
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hz

theorem summable_norm_geomDerivTerm {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ => ‖geomDerivTerm z m‖) := by
  have hr : ‖(‖z‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).summable
  refine hs.congr (fun m => ?_)
  rw [norm_geomDerivTerm, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]

/-- Product of `(j_i + 1) z_i^{j_i}` summed over `j : Fin n → ℕ` equals `∏_i (1 - z_i)^{-2}`. -/
theorem tsum_prod_geomDerivTerm :
    ∀ {n : ℕ} {z : Fin n → ℂ}, (∀ i, ‖z i‖ < 1) →
      (∑' j : Fin n → ℕ, ∏ i : Fin n, geomDerivTerm (z i) (j i)) =
        ∏ i : Fin n, (1 / (1 - z i) ^ 2)
  | 0, z, _ => by
      rw [tsum_fintype]
      simp
  | n + 1, z, hz => by
      have htail : ∀ i : Fin n, ‖z i.succ‖ < 1 := fun i => hz i.succ
      have hs_tail : Summable (fun j : Fin n → ℕ => ‖∏ i : Fin n, geomDerivTerm (z i.succ) (j i)‖) := by
        have hm := PolydiscKernel.summable_majorant (z := fun i : Fin n => z i.succ) htail
        have hpos : (2 * Real.pi ^ n : ℝ) ≠ 0 := by positivity
        have hm' := hm.mul_left (2 * Real.pi ^ n)
        refine hm'.congr (fun j => ?_)
        unfold PolydiscKernel.majorant
        rw [← mul_assoc, mul_one_div_cancel hpos, one_mul, norm_prod]
        exact Finset.prod_congr rfl (fun i _ => (norm_geomDerivTerm _ _).symm)
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
      have hcongr : (fun p : ℕ × (Fin n → ℕ) =>
            ∏ i : Fin (n + 1), geomDerivTerm (z i) (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ) p i)) =
          (fun p : ℕ × (Fin n → ℕ) =>
            geomDerivTerm (z 0) p.1 * ∏ i : Fin n, geomDerivTerm (z i.succ) (p.2 i)) := by
        funext p
        rw [Fin.prod_univ_succ]
        simp [Fin.consEquiv]
      rw [hcongr, ← tsum_mul_tsum_of_summable_norm (summable_norm_geomDerivTerm (hz 0)) hs_tail,
        (hasSum_geomDerivTerm (hz 0)).tsum_eq, tsum_prod_geomDerivTerm htail, Fin.prod_univ_succ]

/-- Dimension-`n` Szegő power-series kernel `S_n(x_0, ..., x_{n-1})`. -/
def szegoSeries {n : ℕ} (x : Fin n → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) ^ n)) *
    ∑' j : Fin n → ℕ,
      (((∏ i : Fin n, ((j i : ℝ) + 1)) / (∑ i : Fin n, ((j i : ℝ) + 1)) : ℝ) : ℂ) *
        ∏ i : Fin n, x i ^ j i

/-- `PolydiscKernel.kernel w v` agrees identically with `szegoSeries (fun i => w i * conj (v i))`. -/
theorem kernel_eq_szegoSeries {n : ℕ} (w v : Fin n → ℂ) :
    PolydiscKernel.kernel w v = szegoSeries (fun i => w i * conj (v i)) := by
  unfold PolydiscKernel.kernel szegoSeries
  have hterm : ∀ j : Fin n → ℕ, PolydiscKernel.term w j v =
      (1 / (2 * (Real.pi : ℂ) ^ n)) *
        ((((∏ i : Fin n, ((j i : ℝ) + 1)) / (∑ i : Fin n, ((j i : ℝ) + 1)) : ℝ) : ℂ) *
          ∏ i : Fin n, (w i * conj (v i)) ^ j i) := by
    intro j
    unfold PolydiscKernel.term PolydiscKernel.coefficient PolydiscMoments.monomial
    simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]

/-- Termwise integrand in the Schwinger representation of `2 π^n S_n(x)`. -/
def schwingerSeriesTerm {n : ℕ} (x : Fin n → ℂ) (j : Fin n → ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (n - 1) * ∏ i : Fin n, geomDerivTerm ((t : ℂ) * x i) (j i)

private theorem schwingerSeriesTerm_eq_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (j : Fin n → ℕ) (t : ℝ) :
    schwingerSeriesTerm x j t =
      (∏ i : Fin n, (((j i : ℂ) + 1) * x i ^ j i)) *
        ((t ^ ((n - 1) + ∑ i : Fin n, j i) : ℝ) : ℂ) := by
  unfold schwingerSeriesTerm geomDerivTerm
  have hprod : (∏ i : Fin n, (((j i : ℂ) + 1) * ((t : ℂ) * x i) ^ j i)) =
      (∏ i : Fin n, (((j i : ℂ) + 1) * x i ^ j i)) * (t : ℂ) ^ (∑ i : Fin n, j i) := by
    simp only [mul_pow, ← mul_assoc, mul_right_comm _ ((t : ℂ) ^ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  push_cast
  rw [pow_add]
  ring

private theorem integral_schwingerSeriesTerm {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (j : Fin n → ℕ) :
    (∫ t in (0 : ℝ)..1, schwingerSeriesTerm x j t) =
      (((∏ i : Fin n, ((j i : ℝ) + 1)) / (∑ i : Fin n, ((j i : ℝ) + 1)) : ℝ) : ℂ) *
        ∏ i : Fin n, x i ^ j i := by
  let K : ℕ := (n - 1) + ∑ i : Fin n, j i
  have hK : K + 1 = ∑ i : Fin n, (j i + 1) := by
    dsimp [K]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  simp_rw [schwingerSeriesTerm_eq_pow hn x j]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_complex_ofReal, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have hcast : ((K : ℝ) + 1) = ∑ i : Fin n, ((j i : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hK
    simpa [Nat.cast_sum, Nat.cast_add, add_comm] using this
  simp only [one_pow, zero_pow (Nat.succ_ne_zero K), sub_zero, Finset.prod_mul_distrib]
  rw [hcast]
  push_cast
  ring

/-- **Schwinger Integral Representation (`Lemma 1.4`, eq. `(1.14)` part 1):**
For `n ≥ 1` and `x ∈ 𝔻^n`, `2 π^n S_n(x) = ∫_0^1 t^{n-1} / (∏_i (1 - t x_i)^2) dt`. -/
theorem schwinger_integral_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℂ} (hx : ∀ i, ‖x i‖ < 1) :
    2 * (Real.pi : ℂ) ^ n * szegoSeries x =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) / ∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2 := by
  have hcont (j : Fin n → ℕ) : Continuous (schwingerSeriesTerm x j) := by
    unfold schwingerSeriesTerm geomDerivTerm
    fun_prop
  have hI (j : Fin n → ℕ) : IntegrableOn (schwingerSeriesTerm x j) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((hcont j).intervalIntegrable 0 1)
  let B : (Fin n → ℕ) → ℝ := fun j => ∏ i : Fin n, (((j i : ℝ) + 1) * ‖x i‖ ^ j i)
  have hB_summ : Summable B := by
    have hm := PolydiscKernel.summable_majorant hx
    have hpos : (2 * Real.pi ^ n : ℝ) ≠ 0 := by positivity
    exact (hm.mul_left (2 * Real.pi ^ n)).congr (fun j => by
      unfold PolydiscKernel.majorant B
      rw [← mul_assoc, mul_one_div_cancel hpos, one_mul])
  have hnorm_le (j : Fin n → ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖schwingerSeriesTerm x j t‖ ≤ B j := by
    unfold schwingerSeriesTerm B
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_prod]
    have ht_pow : t ^ (n - 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
    refine (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) ht_pow).trans ?_
    gcongr with i
    rw [norm_geomDerivTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg (x i)))
        (mul_le_of_le_one_left (norm_nonneg (x i)) ht.2) (j i))
      (by positivity)
  have hmaj (j : Fin n → ℕ) : (∫ t in Ioc (0 : ℝ) 1, ‖schwingerSeriesTerm x j t‖) ≤ B j := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one ((hcont j).norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := B j)) (fun t ht => hnorm_le j ht)
    simpa using h
  have hsum_int : Summable (fun j : Fin n → ℕ => ∫ t in Ioc (0 : ℝ) 1, ‖schwingerSeriesTerm x j t‖) :=
    hB_summ.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hmaj
  have hres := hasSum_integral_of_summable_integral_norm hI hsum_int
  have htsum_eq : (∫ t in Ioc (0 : ℝ) 1, ∑' j : Fin n → ℕ, schwingerSeriesTerm x j t) =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) / ∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    have hxt : ∀ i : Fin n, ‖(t : ℂ) * x i‖ < 1 := by
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg (x i)) ht.2).trans_lt (hx i)
    unfold schwingerSeriesTerm
    rw [tsum_mul_left, tsum_prod_geomDerivTerm hxt]
    simp [div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [htsum_eq] at hres
  simp_rw [← intervalIntegral.integral_of_le zero_le_one, integral_schwingerSeriesTerm hn x] at hres
  have hpi_ne : (2 * (Real.pi : ℂ) ^ n) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  unfold szegoSeries
  rw [← mul_assoc, mul_one_div_cancel hpi_ne, one_mul]
  exact hres.tsum_eq

/-- Auxiliary product `g(t) = t^{n-1} ∏_{k ≠ 0} (1 - t x_k)^{-2}` in Lemma 1.4. -/
def schwingerAux {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (t : ℝ) : ℂ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  (t : ℂ) ^ (n - 1) * ∏ k ∈ Finset.univ.erase i₀, ((1 - (t : ℂ) * x k) ^ 2)⁻¹

/-- Explicit derivative `g'(t)` of `schwingerAux` on `[0, 1]`. -/
def schwingerAuxDeriv {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (t : ℝ) : ℂ :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let rest : Finset (Fin n) := Finset.univ.erase i₀
  ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 2) * (∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) +
    (t : ℂ) ^ (n - 1) *
      ∑ m ∈ rest,
        (∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) *
          (2 * x m * ((1 - (t : ℂ) * x m) ^ 3)⁻¹)

private theorem one_sub_mul_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - (t : ℂ) * z ≠ 0 := by
  intro heq
  have h1 : (1 : ℂ) = (t : ℂ) * z := sub_eq_zero.mp heq
  have hn := congrArg norm h1
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hn
  linarith [mul_le_of_le_one_left (norm_nonneg z) ht.2]

private theorem hasDerivAt_prod_aux {ι : Type*} [DecidableEq ι] (u : Finset ι)
    {f : ι → ℂ → ℂ} {f' : ι → ℂ} {w : ℂ}
    (hf : ∀ k ∈ u, HasDerivAt (f k) (f' k) w) :
    HasDerivAt (fun z => ∏ k ∈ u, f k z)
      (∑ m ∈ u, (∏ k ∈ u.erase m, f k w) * f' m) w := by
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const w (1 : ℂ)
  | @insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    refine ((hf a (Finset.mem_insert_self a u)).mul
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hma : a ≠ m := fun h => ha (h ▸ hm)
    rw [Finset.erase_insert_of_ne hma,
      Finset.prod_insert (fun hc => ha (Finset.mem_of_mem_erase hc)), mul_assoc]

private theorem continuous_prod_aux {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ u, Continuous (f i)) :
    Continuous (fun t => ∏ i ∈ u, f i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem continuousOn_prod_aux {ι : Type*} {s : Set ℝ} (u : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun t => ∏ i ∈ u, f i t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem intervalIntegrable_sum_aux {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ u, f i t) volume 0 1 := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem intervalIntegral_sum_aux {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ u, f i t) = ∑ i ∈ u, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a u))
      (intervalIntegrable_sum_aux u (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem hasDerivAt_schwingerAux {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℂ}
    (hx : ∀ i, ‖x i‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (schwingerAux hn x) (schwingerAuxDeriv hn x t) t := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let rest : Finset (Fin n) := Finset.univ.erase i₀
  let w : ℂ := (t : ℂ)
  have hpow : HasDerivAt (fun u : ℂ => u ^ (n - 1)) (((n - 1 : ℕ) : ℂ) * w ^ (n - 2)) w :=
    (hasDerivAt_pow (n - 1) w).congr_deriv (by rw [show n - 1 - 1 = n - 2 by omega])
  have hfac : ∀ k ∈ rest,
      HasDerivAt (fun u : ℂ => ((1 - u * x k) ^ 2)⁻¹) (2 * x k * ((1 - w * x k) ^ 3)⁻¹) w := by
    intro k _
    have hnz : 1 - w * x k ≠ 0 := one_sub_mul_ne_zero (hx k) ht
    have hlin : HasDerivAt (fun u : ℂ => 1 - u * x k) (-x k) w := by
      simpa using ((hasDerivAt_id w).mul_const (x k)).const_sub 1
    have hsq : HasDerivAt (fun u : ℂ => (1 - u * x k) ^ 2) (2 * (1 - w * x k) * (-x k)) w := by
      convert (hlin.pow 2) using 1
      push_cast; ring
    refine (hsq.inv (pow_ne_zero 2 hnz)).congr_deriv ?_
    field_simp [hnz]
  have hprod := hasDerivAt_prod_aux rest hfac
  exact ((hpow.mul hprod).comp_ofReal).congr_deriv (by unfold schwingerAuxDeriv; simp [w, i₀, rest])

private theorem continuousOn_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set ℝ} (u : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun t => ∑ i ∈ u, f i t) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Schwinger Integration-by-Parts Identity (`Lemma 1.4`, eq. `(1.14)` part 2):**
For `n ≥ 2`, `x ∈ 𝔻^n`, and `x_0 ≠ 0`,
`2 π^n S_n(x) = 1 / (x_0 (1 - x_0) ∏_{k ≠ 0} (1 - x_k)^2) - (1 / x_0) ∫_0^1 g'(t) / (1 - t x_0) dt`. -/
theorem schwinger_ibp_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℂ}
    (hx : ∀ i, ‖x i‖ < 1) (hx0 : x ⟨0, by omega⟩ ≠ 0) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let rest : Finset (Fin n) := Finset.univ.erase i₀
    2 * (Real.pi : ℂ) ^ n * szegoSeries x =
      1 / (x i₀ * (1 - x i₀) * ∏ k ∈ rest, (1 - x k) ^ 2) -
        (1 / x i₀) * ∫ t in (0 : ℝ)..1, schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀) := by
  intro i₀ rest
  rw [schwinger_integral_eq (by omega) hx]
  let H : ℝ → ℂ := fun t => (x i₀ * (1 - (t : ℂ) * x i₀))⁻¹
  let F : ℝ → ℂ := fun t => schwingerAux hn x t * H t
  let f1 : ℝ → ℂ := fun t => (t : ℂ) ^ (n - 1) / ∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2
  let f2 : ℝ → ℂ := fun t => (1 / x i₀) * (schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀))
  have hH_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (((1 - (t : ℂ) * x i₀) ^ 2)⁻¹) t := by
    intro t ht
    have hnz : 1 - (t : ℂ) * x i₀ ≠ 0 := one_sub_mul_ne_zero (hx i₀) ht
    have hlin : HasDerivAt (fun u : ℂ => x i₀ * (1 - u * x i₀)) (-(x i₀ ^ 2)) (t : ℂ) := by
      have h1 : HasDerivAt (fun u : ℂ => 1 - u * x i₀) (-x i₀) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const (x i₀)).const_sub 1
      exact (h1.const_mul (x i₀)).congr_deriv (by ring)
    have hinv := (hlin.inv (mul_ne_zero hx0 hnz)).comp_ofReal
    refine hinv.congr_deriv ?_
    rw [neg_neg, mul_pow, ← div_div, div_self (pow_ne_zero 2 hx0), one_div]
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f1 t + f2 t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (hasDerivAt_schwingerAux hn hx ht).mul (hH_deriv t ht)
    refine hd.congr_deriv ?_
    have hnz0 : 1 - (t : ℂ) * x i₀ ≠ 0 := one_sub_mul_ne_zero (hx i₀) ht
    have hprod_split : (∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2) =
        (1 - (t : ℂ) * x i₀) ^ 2 * ∏ k ∈ rest, (1 - (t : ℂ) * x k) ^ 2 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (1 - (t : ℂ) * x k) ^ 2) (Finset.mem_univ i₀)]
    dsimp only [f1, f2, H, schwingerAux]
    rw [hprod_split, Finset.prod_inv_distrib]
    field_simp [hx0, hnz0]
    ring
  have hlin_c : ∀ k : Fin n, Continuous (fun t : ℝ => 1 - (t : ℂ) * x k) :=
    fun k => continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hf1_cont : ContinuousOn f1 (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    dsimp only [f1]
    have hc1 : Continuous (fun t : ℝ => (t : ℂ) ^ (n - 1)) := Complex.continuous_ofReal.pow (n - 1)
    have hc2 : Continuous (fun t : ℝ => ∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2) :=
      continuous_prod_aux Finset.univ (fun i _ => (hlin_c i).pow 2)
    exact hc1.continuousOn.div hc2.continuousOn
      (fun t ht => Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 2 (one_sub_mul_ne_zero (hx i) ht)))
  have hf2_cont : ContinuousOn (fun t : ℝ => schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀))
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hnum : ContinuousOn (schwingerAuxDeriv hn x) (Icc (0 : ℝ) 1) := by
      unfold schwingerAuxDeriv
      refine ContinuousOn.add
        ((continuous_const.mul (Complex.continuous_ofReal.pow (n - 2))).continuousOn.mul ?_)
        ((Complex.continuous_ofReal.pow (n - 1)).continuousOn.mul ?_)
      · exact continuousOn_prod_aux _ (fun k _ => ContinuousOn.inv₀ ((hlin_c k).pow 2).continuousOn
          (fun t ht => pow_ne_zero 2 (one_sub_mul_ne_zero (hx k) ht)))
      · refine continuousOn_sum_aux _ (fun m _ => ContinuousOn.mul ?_ ?_)
        · exact continuousOn_prod_aux _ (fun k _ => ContinuousOn.inv₀ ((hlin_c k).pow 2).continuousOn
            (fun t ht => pow_ne_zero 2 (one_sub_mul_ne_zero (hx k) ht)))
        · exact ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ((hlin_c m).pow 3).continuousOn
            (fun t ht => pow_ne_zero 3 (one_sub_mul_ne_zero (hx m) ht)))
    exact hnum.div (hlin_c i₀).continuousOn (fun t ht => one_sub_mul_ne_zero (hx i₀) ht)
  have hint1 : IntervalIntegrable f1 volume 0 1 := hf1_cont.intervalIntegrable
  have hint2 : IntervalIntegrable f2 volume 0 1 := (continuousOn_const.mul hf2_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hF0 : F 0 = 0 := by
    have hn1 : n - 1 ≠ 0 := by omega
    simp [F, schwingerAux, zero_pow hn1]
  have hF1 : F 1 = 1 / (x i₀ * (1 - x i₀) * ∏ k ∈ rest, (1 - x k) ^ 2) := by
    dsimp [F, schwingerAux, H, rest, i₀]
    simp only [one_pow, one_mul, one_div]
    rw [Finset.prod_inv_distrib, mul_comm, ← mul_inv]
  have hsub : ∫ t in (0 : ℝ)..1, f2 t =
      (1 / x i₀) * ∫ t in (0 : ℝ)..1, schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀) :=
    intervalIntegral.integral_const_mul _ _
  rw [hF0, sub_zero, hF1, hsub] at hftc
  exact eq_sub_iff_add_eq.mpr hftc

/-- Explicit cone separation factor `M_n = (1536 (n - 1) 64^{n - 1})^2`. -/
def coneSep (n : ℕ) : ℝ := (1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1)) ^ 2

/-- Explicit cone angular cutoff `θ_n = 1 / (4 M_n)`. -/
def coneAngle (n : ℕ) : ℝ := 1 / (4 * coneSep n)

/-- Explicit cone kernel lower-bound constant `γ_n = 1 / (2^{n+3} 9^{n-1} π^n)`. -/
def coneGamma (n : ℕ) : ℝ := 1 / (2 ^ (n + 3) * 9 ^ (n - 1) * Real.pi ^ n)

theorem coneSep_ge_sixteen {n : ℕ} (hn : 2 ≤ n) : 16 ≤ coneSep n := by
  unfold coneSep
  have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have h2 : (64 : ℝ) ≤ 64 ^ (n - 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) (show 1 ≤ n - 1 by omega)
  have h3 : (4 : ℝ) ≤ 1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) := by nlinarith
  nlinarith

theorem coneSep_pos {n : ℕ} (hn : 2 ≤ n) : 0 < coneSep n :=
  lt_of_lt_of_le (by norm_num) (coneSep_ge_sixteen hn)

theorem coneAngle_pos {n : ℕ} (hn : 2 ≤ n) : 0 < coneAngle n := by
  unfold coneAngle
  have := coneSep_pos hn
  positivity

theorem coneAngle_lt_eighth {n : ℕ} (hn : 2 ≤ n) : coneAngle n < 1 / 8 := by
  unfold coneAngle
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) (coneSep_pos hn)) (by norm_num)]
  linarith [coneSep_ge_sixteen hn]

theorem coneGamma_pos (n : ℕ) : 0 < coneGamma n := by
  unfold coneGamma
  positivity

private theorem integral_inv_one_sub_add_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, 1 / (1 - t + a)) ≤ 2 / Real.sqrt a := by
  let c := Real.sqrt a
  have hc : 0 < c := Real.sqrt_pos.mpr ha
  have hc_sq : c ^ 2 = a := Real.sq_sqrt ha.le
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / (1 - t + a)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).add continuousOn_const) ?_
    intro t ht
    have h1 : 0 < 1 - t + a := by linarith [ht.2]
    exact h1.ne'
  have hcont2 : ContinuousOn (fun t : ℝ => 2 * (1 / (1 - t + c) ^ 2)) (uIcc 0 1) :=
    continuousOn_const.mul (OppositeHolder.continuousFactor hc)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hcont1.intervalIntegrable
    hcont2.intervalIntegrable (fun t ht => by
      have hu : 0 ≤ 1 - t := by linarith [ht.2]
      have hu2 : 1 - t + 1 ≤ 2 := by linarith [ht.1]
      have hden1 : 0 < 1 - t + a := by linarith
      have hden2 : 0 < (1 - t + c) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
      have hcs : (1 - t + c) ^ 2 ≤ (1 - t + a) * (1 - t + 1) := by
        nlinarith [sq_nonneg (1 - c), hc_sq, mul_nonneg hu (sq_nonneg (1 - c))]
      nlinarith)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, OppositeHolder.squared_integral hc]
  have hpos : 0 ≤ 1 / (1 + c) := by positivity
  dsimp [c] at hpos ⊢
  rw [mul_sub, mul_one_div]
  linarith

private theorem integral_inv_prod_cubic_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, 1 / ((1 - t + a) * (1 - t + b) ^ 3)) ≤
      1 / (b ^ 2 * Real.sqrt (a * b)) := by
  let c := Real.sqrt (a * b)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hc_sq : c ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / ((1 - t + a) * (1 - t + b) ^ 3)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div (ContinuousOn.mul ?_ (ContinuousOn.pow ?_ 3)) ?_
    · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
    · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
    · intro t ht
      have h1 : 0 < 1 - t + a := by linarith [ht.2]
      have h2 : 0 < 1 - t + b := by linarith [ht.2]
      exact mul_ne_zero h1.ne' (pow_ne_zero 3 h2.ne')
  have hcont2 : ContinuousOn (fun t : ℝ => (1 / b ^ 2) * (1 / (1 - t + c) ^ 2)) (uIcc 0 1) :=
    continuousOn_const.mul (OppositeHolder.continuousFactor hc)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hcont1.intervalIntegrable
    hcont2.intervalIntegrable (fun t ht => by
      have hu : 0 ≤ 1 - t := by linarith [ht.2]
      have hden1 : 0 < (1 - t + a) * (1 - t + b) ^ 3 := by positivity
      have hden2 : 0 < b ^ 2 * (1 - t + c) ^ 2 := by positivity
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hden1 hden2, one_mul]
      have hcs : (1 - t + c) ^ 2 ≤ (1 - t + a) * (1 - t + b) := by
        have hdiff : (1 - t + a) * (1 - t + b) - (1 - t + c) ^ 2 =
            (1 - t) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
          have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
          have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
          have hab_sq : Real.sqrt a * Real.sqrt b = c := (Real.sqrt_mul ha.le b).symm
          nlinarith
        nlinarith [mul_nonneg hu (sq_nonneg (Real.sqrt a - Real.sqrt b))]
      have hb_le : b ^ 2 ≤ (1 - t + b) ^ 2 :=
        pow_le_pow_left₀ hb.le (by linarith) 2
      have hprod := mul_le_mul hb_le hcs (sq_nonneg _) (by positivity)
      exact hprod.trans_eq (by ring))
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, OppositeHolder.squared_integral hc]
  have hpos : 0 ≤ 1 / (1 + c) := by positivity
  have hle : 1 / c - 1 / (1 + c) ≤ 1 / c := by linarith
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [c]; field_simp)

private theorem disc_factor_lower {r s v t : ℝ}
    (hr : 3 / 4 ≤ r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hv : |v| ≤ s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z : ℂ := (r : ℂ) * (((1 - s : ℝ) : ℂ) - (v : ℂ) * I)
    ‖z‖ < 1 ∧
      (3 / 4) * s ≤ ‖1 - z‖ ∧
      ‖1 - z‖ ≤ (1 - r) + 2 * s ∧
      (1 / 8) * ((1 - t) + ‖1 - z‖) ≤ ‖1 - (t : ℂ) * z‖ := by
  intro z
  have hw_sq : ‖(((1 - s : ℝ) : ℂ) - (v : ℂ) * I)‖ ^ 2 < 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (((1 - s : ℝ) : ℂ) - (v : ℂ) * I).re = 1 - s := by simp
    have him : (((1 - s : ℝ) : ℂ) - (v : ℂ) * I).im = -v := by simp
    rw [Complex.normSq_apply, hre, him]
    have hv2 : v ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hs0])
    nlinarith
  have hw_lt : ‖(((1 - s : ℝ) : ℂ) - (v : ℂ) * I)‖ < 1 := by
    nlinarith [norm_nonneg (((1 - s : ℝ) : ℂ) - (v : ℂ) * I)]
  have hz_lt : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hw_lt.le).trans_lt hr1
  have h1z_re : (1 - z).re = (1 - r) + r * s := by
    dsimp [z]
    simp
    ring
  have h1z_im : (1 - z).im = r * v := by
    dsimp [z]
    simp
  have hb_lo : (3 / 4) * s ≤ ‖1 - z‖ := by
    have hre_le : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
    rw [h1z_re] at hre_le
    nlinarith
  have hb_hi : ‖1 - z‖ ≤ (1 - r) + 2 * s := by
    have hle := Complex.norm_le_abs_re_add_abs_im (1 - z)
    rw [h1z_re, h1z_im, abs_of_pos (by nlinarith), abs_mul, abs_of_pos (by linarith)] at hle
    have hrv : r * |v| ≤ s := by nlinarith
    nlinarith
  refine ⟨hz_lt, hb_lo, hb_hi, ?_⟩
  by_cases ht_half : (1 / 2 : ℝ) ≤ t
  · have hre_t : (1 - (t : ℂ) * z).re = (1 - t) + t * (1 - z).re := by
      simp
      ring
    have hre_ge4 : (1 / 4) * ‖1 - z‖ ≤ (1 - z).re := by
      rw [h1z_re]
      nlinarith
    have hre_le : (1 - (t : ℂ) * z).re ≤ ‖1 - (t : ℂ) * z‖ := Complex.re_le_norm _
    rw [hre_t] at hre_le
    have hmul : (1 / 8) * ‖1 - z‖ ≤ t * (1 - z).re := by
      calc (1 / 8) * ‖1 - z‖ = (1 / 2) * ((1 / 4) * ‖1 - z‖) := by ring
        _ ≤ t * (1 - z).re := mul_le_mul ht_half hre_ge4 (by positivity) (by linarith [ht.1])
    linarith [ht.2]
  · push_neg at ht_half
    have hnorm_tz : (1 / 2 : ℝ) ≤ ‖1 - (t : ℂ) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at htri
      have htz : t * ‖z‖ ≤ 1 / 2 := by nlinarith [hz_lt.le, norm_nonneg z]
      linarith
    have hub : (1 - t) + ‖1 - z‖ ≤ 4 := by linarith [ht.1]
    linarith

private theorem circle_factor_lower {r θ t : ℝ}
    (hr : 3 / 4 ≤ r) (hr1 : r < 1) (hδθ : 1 - r ≤ θ) (hθ_pi : θ ≤ Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let x0 : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * I)
    ‖x0‖ < 1 ∧
      x0 ≠ 0 ∧
      0 < ‖1 - x0‖ ∧
      ‖1 - x0‖ ≤ 2 * θ ∧
      (1 / 9) * ((1 - t) + ‖1 - x0‖) ≤ ‖1 - (t : ℂ) * x0‖ := by
  intro x0
  have hδ : 0 < 1 - r := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le hδ hδθ
  have hx0_norm : ‖x0‖ = r := by
    dsimp [x0]
    rw [norm_mul, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx0_lt : ‖x0‖ < 1 := hx0_norm.trans_lt hr1
  have hx0_ne : x0 ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hx0_norm
    linarith
  have ha_pos : 0 < ‖1 - x0‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) x0
    rw [norm_one, hx0_norm] at htri
    linarith
  have ha_hi : ‖1 - x0‖ ≤ 2 * θ := by
    have hsplit : 1 - x0 = ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - Complex.exp (-(θ : ℂ) * I)) := by
      dsimp [x0]
      push_cast
      ring
    rw [hsplit]
    have htri := norm_add_le (((1 - r : ℝ) : ℂ)) ((r : ℂ) * (1 - Complex.exp (-(θ : ℂ) * I)))
    have h1 : ‖((1 - r : ℝ) : ℂ)‖ = 1 - r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    have h2 : ‖1 - Complex.exp (-(θ : ℂ) * I)‖ ≤ θ := by
      rw [norm_sub_rev, show -(θ : ℂ) * I = I * ((-θ : ℝ) : ℂ) by push_cast; ring]
      simpa [Real.norm_eq_abs, abs_of_pos hθ0] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
    have h3 : ‖(r : ℂ) * (1 - Complex.exp (-(θ : ℂ) * I))‖ ≤ θ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg (1 - Complex.exp (-(θ : ℂ) * I))]
    linarith
  refine ⟨hx0_lt, hx0_ne, ha_pos, ha_hi, ?_⟩
  let u : ℝ := 1 - t * r
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith [ht.1, ht.2]
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith [ht.1]
  have hang : |-θ| ≤ Real.pi := by rw [abs_neg, abs_of_pos hθ0]; exact hθ_pi
  have hlem := (BidiscDistance.lemma_3_3 hu0 hu1 hang).2.1
  have hrew : (((1 - u : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I)) = (t : ℂ) * x0 := by
    dsimp [u, x0]
    push_cast
    ring
  rw [hrew, abs_neg, abs_of_pos hθ0] at hlem
  have hu_ge : 1 - t ≤ u := by dsimp [u]; nlinarith [ht.1]
  have hpi : 1 + Real.pi ≤ 9 / 2 := by linarith [Real.pi_lt_d2]
  have hdiv : (1 - t + θ) / (9 / 2) ≤ (u + θ) / (1 + Real.pi) := by
    have h1 : (1 - t + θ) / (9 / 2) ≤ (u + θ) / (9 / 2) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (u + θ) / (9 / 2) ≤ (u + θ) / (1 + Real.pi) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpi
    exact h1.trans h2
  have half_a : (1 / 2) * ‖1 - x0‖ ≤ θ := by linarith
  have hfinal : (1 / 9) * ((1 - t) + ‖1 - x0‖) ≤ (1 - t + θ) / (9 / 2) := by linarith [ht.2]
  exact hfinal.trans (hdiv.trans hlem)

/-- **Lemma 1.4 (`Schwinger Cone Lower Bound for S_n`):**
For every `n ≥ 2`, `3/4 ≤ r < 1`, `1 - r ≤ θ ≤ coneAngle n`, and `coneSep n * θ ≤ s_k ≤ 1/2`,
`|v_k| ≤ s_k` (`k ≠ 0`), the topological-boundary `n`-polydisc Szegő kernel satisfies `‖x_k‖ < 1` for all `k` and
`coneGamma n / (θ * ∏_{k ≠ 0} s_k^2) ≤ ‖szegoSeries x‖`. -/
theorem schwinger_cone_lower_bound {n : ℕ} (hn : 2 ≤ n) {r θ : ℝ}
    {s v : Fin n → ℝ}
    (hr : 3 / 4 ≤ r) (hr1 : r < 1)
    (hδθ : 1 - r ≤ θ) (hθ : θ ≤ coneAngle n)
    (hs_lo : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), coneSep n * θ ≤ s k)
    (hs_hi : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), s k ≤ 1 / 2)
    (hv : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), |v k| ≤ s k) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let rest : Finset (Fin n) := Finset.univ.erase i₀
    let x : Fin n → ℂ := fun k =>
      if k = i₀ then (r : ℂ) * Complex.exp (-(θ : ℂ) * I)
      else (r : ℂ) * (((1 - s k : ℝ) : ℂ) - (v k : ℂ) * I)
    (∀ k, ‖x k‖ < 1) ∧
      coneGamma n / (θ * ∏ k ∈ rest, (s k) ^ 2) ≤ ‖szegoSeries x‖ := by
  intro i₀ rest x
  have hδ_pos : 0 < 1 - r := by linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le hδ_pos hδθ
  have hθ_pi : θ ≤ Real.pi := by
    have := coneAngle_lt_eighth hn
    linarith [Real.pi_gt_three]
  have hM_pos : 0 < coneSep n := coneSep_pos hn
  have hM16 : 16 ≤ coneSep n := coneSep_ge_sixteen hn
  have hs_pos : ∀ k ∈ rest, 0 < s k := fun k hk =>
    lt_of_lt_of_le (mul_pos hM_pos hθ_pos) (hs_lo k hk)
  have hx_lt : ∀ k : Fin n, ‖x k‖ < 1 := by
    intro k
    by_cases hk : k = i₀
    · subst hk
      simpa [x] using (circle_factor_lower hr hr1 hδθ hθ_pi ⟨zero_le_one, le_rfl⟩).1
    · have hk' : k ∈ rest := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      simpa [x, hk] using
        (disc_factor_lower hr hr1 (hs_pos k hk') (hs_hi k hk') (hv k hk') ⟨zero_le_one, le_rfl⟩).1
  refine ⟨hx_lt, ?_⟩
  have hx0_eq : x i₀ = (r : ℂ) * Complex.exp (-(θ : ℂ) * I) := by simp [x]
  have hx0_props := circle_factor_lower hr hr1 hδθ hθ_pi ⟨zero_le_one, le_rfl⟩
  rw [← hx0_eq] at hx0_props
  obtain ⟨_, hx0_ne, ha_pos, ha_hi, _⟩ := hx0_props
  let a : ℝ := ‖1 - x i₀‖
  let b : Fin n → ℝ := fun k => ‖1 - x k‖
  have hb_props : ∀ k ∈ rest, (3 / 4) * s k ≤ b k ∧ b k ≤ 3 * s k := by
    intro k hk
    have hk_ne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    have hxk : x k = (r : ℂ) * (((1 - s k : ℝ) : ℂ) - (v k : ℂ) * I) := by simp [x, hk_ne]
    have hd := disc_factor_lower hr hr1 (hs_pos k hk) (hs_hi k hk) (hv k hk) ⟨zero_le_one, le_rfl⟩
    rw [← hxk] at hd
    have hδ_le_sk : 1 - r ≤ s k := by
      have := hs_lo k hk
      nlinarith
    exact ⟨hd.2.1, by dsimp [b]; linarith [hd.2.2.1]⟩
  have hb_pos : ∀ k ∈ rest, 0 < b k := fun k hk => by
    have hsk := hs_pos k hk
    linarith [(hb_props k hk).1]
  have hprod_b_pos : 0 < ∏ k ∈ rest, (b k) ^ 2 :=
    Finset.prod_pos (fun k hk => sq_pos_of_pos (hb_pos k hk))
  have hibp := schwinger_ibp_eq hn hx_lt hx0_ne
  dsimp only at hibp
  let mainTerm : ℂ := 1 / (x i₀ * (1 - x i₀) * ∏ k ∈ rest, (1 - x k) ^ 2)
  let remInt : ℂ := (1 / x i₀) * ∫ t in (0 : ℝ)..1, schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀)
  have hx0_norm : ‖x i₀‖ = r := by
    rw [hx0_eq, norm_mul, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hmain_norm : 1 / (a * ∏ k ∈ rest, (b k) ^ 2) ≤ ‖mainTerm‖ := by
    dsimp [mainTerm]
    rw [norm_div, norm_one, norm_mul, norm_mul, hx0_norm, norm_prod]
    simp_rw [norm_pow]
    change 1 / (a * ∏ k ∈ rest, (b k) ^ 2) ≤ 1 / (r * a * ∏ k ∈ rest, (b k) ^ 2)
    have hr_pos : 0 < r := by linarith
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_pos ha_pos hprod_b_pos])
  -- Pointwise upper bound on the remainder integrand on [0, 1]
  let P_inv : ℝ := ∏ k ∈ rest, (1 / (b k) ^ 2)
  have hP_eq : P_inv = 1 / ∏ k ∈ rest, (b k) ^ 2 := by
    dsimp [P_inv]
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have hP_pos : 0 < P_inv := by rw [hP_eq]; positivity
  let maj : ℝ → ℝ := fun t =>
    9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv * (1 / (1 - t + a)) +
      ∑ m ∈ rest, 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
        (1 / ((1 - t + a) * (1 - t + b m) ^ 3))
  have hcard_rest : rest.card = n - 1 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hpnt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀)‖ ≤ maj t := by
    intro t ht
    have hc0 := (circle_factor_lower hr hr1 hδθ hθ_pi ht).2.2.2.2
    rw [← hx0_eq] at hc0
    have hd0_pos : 0 < (1 / 9 : ℝ) * ((1 - t) + a) := by dsimp [a]; positivity [ht.2]
    have hinv0 : ‖1 - (t : ℂ) * x i₀‖⁻¹ ≤ 9 * (1 / (1 - t + a)) := by
      have hle := (inv_le_inv₀ (hd0_pos.trans_le hc0) hd0_pos).mpr hc0
      exact hle.trans_eq (by field_simp)
    have hdk : ∀ k ∈ rest, (1 / 8 : ℝ) * ((1 - t) + b k) ≤ ‖1 - (t : ℂ) * x k‖ := by
      intro k hk
      have hk_ne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      have hxk : x k = (r : ℂ) * (((1 - s k : ℝ) : ℂ) - (v k : ℂ) * I) := by simp [x, hk_ne]
      have hd := (disc_factor_lower hr hr1 (hs_pos k hk) (hs_hi k hk) (hv k hk) ht).2.2.2
      rwa [← hxk] at hd
    have hdk_sq : ∀ k ∈ rest, ‖((1 - (t : ℂ) * x k) ^ 2)⁻¹‖ ≤ 64 * (1 / (b k) ^ 2) := by
      intro k hk
      have hbk := hb_pos k hk
      have hlo : (1 / 8 : ℝ) * b k ≤ ‖1 - (t : ℂ) * x k‖ :=
        (by nlinarith [ht.2] : (1 / 8 : ℝ) * b k ≤ (1 / 8) * ((1 - t) + b k)).trans (hdk k hk)
      rw [norm_inv, norm_pow]
      have hsq := pow_le_pow_left₀ (by positivity) hlo 2
      have hinv := (inv_le_inv₀ (pow_pos (lt_of_lt_of_le (by positivity) hlo) 2)
        (by positivity)).mpr hsq
      exact hinv.trans_eq (by field_simp; ring)
    have hprod_all : ‖∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹‖ ≤ 64 ^ (n - 1) * P_inv := by
      rw [norm_prod]
      calc (∏ k ∈ rest, ‖((1 - (t : ℂ) * x k) ^ 2)⁻¹‖)
          ≤ ∏ k ∈ rest, (64 * (1 / (b k) ^ 2)) := by
            gcongr with k hk
            exact hdk_sq k hk
        _ = 64 ^ rest.card * P_inv := by rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = 64 ^ (n - 1) * P_inv := by rw [hcard_rest]
    rw [norm_div, div_eq_mul_inv]
    unfold schwingerAuxDeriv
    have htri := norm_add_le
      (((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 2) * (∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹))
      ((t : ℂ) ^ (n - 1) * ∑ m ∈ rest,
        (∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) * (2 * x m * ((1 - (t : ℂ) * x m) ^ 3)⁻¹))
    have ht1 : ‖((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 2) *
        (∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹)‖ ≤
        ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      have htp : t ^ (n - 2) ≤ 1 := pow_le_one₀ ht.1 ht.2
      calc ((n - 1 : ℕ) : ℝ) * t ^ (n - 2) * ‖∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹‖
          ≤ ((n - 1 : ℕ) : ℝ) * 1 * (64 ^ (n - 1) * P_inv) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg _)) hprod_all
              (norm_nonneg _) (by positivity)
        _ = ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv := by ring
    have ht2 : ‖(t : ℂ) ^ (n - 1) * ∑ m ∈ rest,
        (∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) *
          (2 * x m * ((1 - (t : ℂ) * x m) ^ 3)⁻¹)‖ ≤
        ∑ m ∈ rest, 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 * (1 / (1 - t + b m) ^ 3) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have htp : t ^ (n - 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
      refine (mul_le_of_le_one_left (norm_nonneg _) htp).trans ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      have hcard_er : (rest.erase m).card = n - 2 := by
        rw [Finset.card_erase_of_mem hm, hcard_rest]
        omega
      have hprod_er : ‖∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹‖ ≤
          64 ^ (n - 2) * (P_inv * (b m) ^ 2) := by
        rw [norm_prod]
        have hp1 : (∏ k ∈ rest.erase m, ‖((1 - (t : ℂ) * x k) ^ 2)⁻¹‖) ≤
            ∏ k ∈ rest.erase m, (64 * (1 / (b k) ^ 2)) := by
          gcongr with k hk
          exact hdk_sq k (Finset.mem_of_mem_erase hk)
        have hp2 : (∏ k ∈ rest.erase m, (1 / (b k) ^ 2)) = P_inv * (b m) ^ 2 := by
          have heq := Finset.mul_prod_erase rest (fun k => 1 / (b k) ^ 2) hm
          have hbm_ne : b m ≠ 0 := (hb_pos m hm).ne'
          dsimp [P_inv]
          rw [← heq]
          field_simp [hbm_ne]
        calc (∏ k ∈ rest.erase m, ‖((1 - (t : ℂ) * x k) ^ 2)⁻¹‖)
            ≤ 64 ^ (rest.erase m).card * ∏ k ∈ rest.erase m, (1 / (b k) ^ 2) := by
              simpa [Finset.prod_mul_distrib, Finset.prod_const] using hp1
          _ = 64 ^ (n - 2) * (P_inv * (b m) ^ 2) := by rw [hcard_er, hp2]
      have hxm_le : ‖x m‖ ≤ 1 := (hx_lt m).le
      have hdm := hdk m hm
      have hdm3 : ((1 / 8 : ℝ) * (1 - t + b m)) ^ 3 ≤ ‖1 - (t : ℂ) * x m‖ ^ 3 :=
        pow_le_pow_left₀ (by positivity [hb_pos m hm, ht.2]) hdm 3
      have hinv_m3 : (‖1 - (t : ℂ) * x m‖ ^ 3)⁻¹ ≤ 512 * (1 / (1 - t + b m) ^ 3) := by
        have hpos3 : 0 < ((1 / 8 : ℝ) * (1 - t + b m)) ^ 3 := by positivity [hb_pos m hm, ht.2]
        exact ((inv_le_inv₀ (hpos3.trans_le hdm3) hpos3).mpr hdm3).trans_eq (by field_simp; ring)
      have hpow64 : (64 : ℝ) ^ (n - 1) = 64 * 64 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      calc ‖∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹‖ *
            (2 * ‖x m‖ * (‖1 - (t : ℂ) * x m‖ ^ 3)⁻¹)
          ≤ (64 ^ (n - 2) * (P_inv * (b m) ^ 2)) * (2 * 1 * (512 * (1 / (1 - t + b m) ^ 3))) :=
            mul_le_mul hprod_er
              (mul_le_mul (mul_le_mul_of_nonneg_left hxm_le zero_le_two) hinv_m3
                (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 * (1 / (1 - t + b m) ^ 3) := by
            rw [hpow64]; ring
    calc ‖_ + _‖ * ‖1 - (t : ℂ) * x i₀‖⁻¹
        ≤ (((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv +
            ∑ m ∈ rest, 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 * (1 / (1 - t + b m) ^ 3)) *
          (9 * (1 / (1 - t + a))) :=
          mul_le_mul (htri.trans (add_le_add ht1 ht2)) hinv0 (inv_nonneg.mpr (norm_nonneg _))
            ((norm_nonneg _).trans (htri.trans (add_le_add ht1 ht2)))
      _ = maj t := by
          dsimp [maj]
          rw [add_mul, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl (fun m _ => ?_)
            field_simp
  have hmaj_cont : ContinuousOn maj (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    dsimp [maj]
    refine ContinuousOn.add ?_ (continuousOn_sum_aux rest (fun m hm => ?_))
    · refine continuousOn_const.mul (continuousOn_const.div
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const) ?_)
      intro t ht
      have h1 : 0 < 1 - t + a := by linarith [ht.2]
      exact h1.ne'
    · refine continuousOn_const.mul (continuousOn_const.div (ContinuousOn.mul ?_ (ContinuousOn.pow ?_ 3)) ?_)
      · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
      · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
      · intro t ht
        have h1 : 0 < 1 - t + a := by linarith [ht.2]
        have h2 : 0 < 1 - t + b m := by linarith [ht.2, hb_pos m hm]
        exact mul_ne_zero h1.ne' (pow_ne_zero 3 h2.ne')
  have hint_maj := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Eventually.of_forall (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => hpnt t ⟨ht.1.le, ht.2⟩))
    hmaj_cont.intervalIntegrable
  -- Evaluate / bound ∫_0^1 maj t dt
  have hmaj_int_le : (∫ t in (0 : ℝ)..1, maj t) ≤
      (3 / 8 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2)) := by
    dsimp [maj]
    have hi1 : IntervalIntegrable
        (fun t : ℝ => 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv * (1 / (1 - t + a))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (continuousOn_const.div
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const) ?_)
      intro t ht
      have h1 : 0 < 1 - t + a := by linarith [ht.2]
      exact h1.ne'
    have hi2 : ∀ m ∈ rest, IntervalIntegrable
        (fun t : ℝ => 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
          (1 / ((1 - t + a) * (1 - t + b m) ^ 3))) volume 0 1 := by
      intro m hm
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (continuousOn_const.div (ContinuousOn.mul ?_ (ContinuousOn.pow ?_ 3)) ?_)
      · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
      · exact (continuousOn_const.sub continuousOn_id).add continuousOn_const
      · intro t ht
        have h1 : 0 < 1 - t + a := by linarith [ht.2]
        have h2 : 0 < 1 - t + b m := by linarith [ht.2, hb_pos m hm]
        exact mul_ne_zero h1.ne' (pow_ne_zero 3 h2.ne')
    have hi2_sum : IntervalIntegrable
        (fun t : ℝ => ∑ m ∈ rest, 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
          (1 / ((1 - t + a) * (1 - t + b m) ^ 3))) volume 0 1 :=
      intervalIntegrable_sum_aux rest hi2
    rw [intervalIntegral.integral_add hi1 hi2_sum,
      intervalIntegral.integral_const_mul, intervalIntegral_sum_aux rest hi2]
    let K_n : ℝ := 1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1)
    have hK_pos : 0 < K_n := by
      dsimp [K_n]
      have : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      positivity
    have hM_eq : coneSep n = K_n ^ 2 := rfl
    have ha_le_invM : a ≤ 1 / K_n ^ 2 := by
      have : a ≤ 2 * coneAngle n := by dsimp [a] at *; linarith [ha_hi]
      unfold coneAngle at this
      rw [hM_eq] at this
      have hhalf : 2 * (1 / (4 * K_n ^ 2)) ≤ 1 / K_n ^ 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [sq_pos_of_pos hK_pos]
      exact this.trans hhalf
    have hsqrt_a : Real.sqrt a ≤ 1 / K_n := by
      have h := Real.sqrt_le_sqrt ha_le_invM
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hK_pos.le] at h
    have hterm1 : 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv *
        (∫ t in (0 : ℝ)..1, 1 / (1 - t + a)) ≤
        (3 / 16 : ℝ) * (P_inv / a) := by
      have hib := integral_inv_one_sub_add_le ha_pos
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
      have h2sqa : 2 / Real.sqrt a = 2 * Real.sqrt a / a := by
        rw [div_eq_div_iff (Real.sqrt_pos.mpr ha_pos).ne' ha_pos.ne']
        nlinarith
      rw [h2sqa] at hib
      calc 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv * (∫ t in (0 : ℝ)..1, 1 / (1 - t + a))
          ≤ 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv * (2 * Real.sqrt a / a) :=
            mul_le_mul_of_nonneg_left hib (by dsimp [P_inv]; positivity)
        _ ≤ 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv * (2 * (1 / K_n) / a) := by
            gcongr
        _ ≤ (3 / 16 : ℝ) * (P_inv / a) := by
            dsimp [K_n]
            have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
            have hne2 : (64 : ℝ) ^ (n - 1) ≠ 0 := by positivity
            have hP0 : 0 ≤ P_inv / a := by dsimp [P_inv]; positivity
            have hrat : 9 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1) * P_inv *
                (2 * (1 / (1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1))) / a) =
                (18 / 1536 : ℝ) * (P_inv / a) := by
              field_simp [hne1, hne2, ha_pos.ne']
              ring
            rw [hrat]
            nlinarith
    have hterm2_each : ∀ m ∈ rest,
        (∫ t in (0 : ℝ)..1,
          9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 * (1 / ((1 - t + a) * (1 - t + b m) ^ 3))) ≤
          (3 / (16 * ((n - 1 : ℕ) : ℝ))) * (P_inv / a) := by
      intro m hm
      rw [intervalIntegral.integral_const_mul]
      have hbm_pos := hb_pos m hm
      have hib := integral_inv_prod_cubic_le ha_pos hbm_pos
      have hab_ratio : a / b m ≤ 4 / K_n ^ 2 := by
        have hbm_lo : (3 / 4) * (coneSep n * θ) ≤ b m :=
          (mul_le_mul_of_nonneg_left (hs_lo m hm) (by norm_num)).trans (hb_props m hm).1
        rw [div_le_div_iff₀ hbm_pos (sq_pos_of_pos hK_pos)]
        rw [hM_eq] at hbm_lo
        nlinarith [ha_hi, mul_nonneg (sq_nonneg K_n) hθ_pos.le]
      have hsqrt_rat : Real.sqrt (a / b m) ≤ 2 / K_n := by
        have h := Real.sqrt_le_sqrt hab_ratio
        rwa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
          Real.sqrt_sq hK_pos.le] at h
      have hrew : 1 / ((b m) ^ 2 * Real.sqrt (a * b m)) =
          (1 / (b m) ^ 2) * (Real.sqrt (a / b m) / a) := by
        have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
        rw [Real.sqrt_mul ha_pos.le, Real.sqrt_div ha_pos.le]
        have hsbm : 0 < Real.sqrt (b m) := Real.sqrt_pos.mpr hbm_pos
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
        field_simp [hbm_pos.ne', ha_pos.ne', hsbm.ne', hsa.ne']
        rw [hsqa, div_self ha_pos.ne']
      rw [hrew] at hib
      calc 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
            (∫ t in (0 : ℝ)..1, 1 / ((1 - t + a) * (1 - t + b m) ^ 3))
          ≤ 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
            ((1 / (b m) ^ 2) * (Real.sqrt (a / b m) / a)) :=
            mul_le_mul_of_nonneg_left hib (by dsimp [P_inv]; positivity)
        _ ≤ 9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 *
            ((1 / (b m) ^ 2) * ((2 / K_n) / a)) := by
            gcongr
        _ = (3 / (16 * ((n - 1 : ℕ) : ℝ))) * (P_inv / a) := by
            dsimp [K_n]
            have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
            have hne2 : (64 : ℝ) ^ (n - 1) ≠ 0 := by positivity
            field_simp [hne1, hne2, ha_pos.ne', hbm_pos.ne']
            ring
    have hsum_le : (∑ m ∈ rest, ∫ t in (0 : ℝ)..1,
        9 * 16 * 64 ^ (n - 1) * P_inv * (b m) ^ 2 * (1 / ((1 - t + a) * (1 - t + b m) ^ 3))) ≤
        (3 / 16 : ℝ) * (P_inv / a) := by
      calc _ ≤ ∑ _m ∈ rest, (3 / (16 * ((n - 1 : ℕ) : ℝ))) * (P_inv / a) :=
            Finset.sum_le_sum hterm2_each
        _ = (rest.card : ℝ) * ((3 / (16 * ((n - 1 : ℕ) : ℝ))) * (P_inv / a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (3 / 16 : ℝ) * (P_inv / a) := by
            rw [hcard_rest]
            have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
            field_simp [hne1]
    have htot := add_le_add hterm1 hsum_le
    refine htot.trans_eq ?_
    rw [hP_eq]
    field_simp [ha_pos.ne', hprod_b_pos.ne']
    ring
  have hrem_norm : ‖remInt‖ ≤ (1 / 2 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2)) := by
    dsimp [remInt]
    rw [norm_mul, norm_div, norm_one, hx0_norm]
    have hr_inv : 1 / r ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc (1 / r) * ‖∫ t in (0 : ℝ)..1, schwingerAuxDeriv hn x t / (1 - (t : ℂ) * x i₀)‖
        ≤ (4 / 3) * ((3 / 8 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2))) :=
          mul_le_mul hr_inv (hint_maj.trans hmaj_int_le) (norm_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2)) := by ring
  have hdiff_norm : (1 / 2 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2)) ≤
      2 * Real.pi ^ n * ‖szegoSeries x‖ := by
    have hlhs : ‖2 * (Real.pi : ℂ) ^ n * szegoSeries x‖ = 2 * Real.pi ^ n * ‖szegoSeries x‖ := by
      rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [← hlhs, hibp]
    change (1 / 2 : ℝ) * _ ≤ ‖mainTerm - remInt‖
    have htri := norm_sub_norm_le mainTerm remInt
    linarith
  have hprod_b_hi : (∏ k ∈ rest, (b k) ^ 2) ≤ 9 ^ (n - 1) * ∏ k ∈ rest, (s k) ^ 2 := by
    calc (∏ k ∈ rest, (b k) ^ 2)
        ≤ ∏ k ∈ rest, (3 * s k) ^ 2 := by
          gcongr with k hk
          exact (hb_props k hk).2
      _ = ∏ k ∈ rest, (9 * (s k) ^ 2) := Finset.prod_congr rfl (fun _ _ => by ring)
      _ = 9 ^ rest.card * ∏ k ∈ rest, (s k) ^ 2 := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = 9 ^ (n - 1) * ∏ k ∈ rest, (s k) ^ 2 := by rw [hcard_rest]
  have hprod_s_pos : 0 < ∏ k ∈ rest, (s k) ^ 2 :=
    Finset.prod_pos (fun k hk => sq_pos_of_pos (hs_pos k hk))
  have ha_prod_hi : a * (∏ k ∈ rest, (b k) ^ 2) ≤ 2 * θ * (9 ^ (n - 1) * ∏ k ∈ rest, (s k) ^ 2) :=
    mul_le_mul ha_hi hprod_b_hi (by positivity) (by positivity)
  have hstep1 : 1 / (4 * 9 ^ (n - 1) * θ * ∏ k ∈ rest, (s k) ^ 2) ≤
      (1 / 2 : ℝ) * (1 / (a * ∏ k ∈ rest, (b k) ^ 2)) := by
    have h1 := one_div_le_one_div_of_le (mul_pos ha_pos hprod_b_pos) ha_prod_hi
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ h2
    field_simp [hθ_pos.ne', hprod_s_pos.ne']
    ring_nf
    exact le_rfl
  have hstep2 : coneGamma n / (θ * ∏ k ∈ rest, (s k) ^ 2) ≤
      (1 / (2 * Real.pi ^ n)) * (1 / (4 * 9 ^ (n - 1) * θ * ∏ k ∈ rest, (s k) ^ 2)) := by
    unfold coneGamma
    have hpow2 : (8 : ℝ) ≤ 2 ^ (n + 3) := by
      have : (2 : ℝ) ^ 3 ≤ 2 ^ (n + 3) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      norm_num at this
      exact this
    rw [div_div, one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpos_r : 0 < 9 ^ (n - 1) * Real.pi ^ n * (θ * ∏ k ∈ rest, (s k) ^ 2) := by positivity
    nlinarith
  have hpi_pos : 0 < 2 * Real.pi ^ n := by positivity
  exact hstep2.trans ((mul_le_mul_of_nonneg_left (hstep1.trans hdiff_norm) (by positivity)).trans_eq
    (by field_simp [hpi_pos.ne']))

end PolydiscSharp

