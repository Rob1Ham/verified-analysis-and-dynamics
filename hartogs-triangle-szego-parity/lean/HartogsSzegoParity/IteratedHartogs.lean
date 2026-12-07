import HartogsSzegoParity.Hartogs2D
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Higher-Dimensional Iterated Hartogs Triangles `bℍ_n ⊂ ℂ^n` (`n ≥ 2`)

This module formalizes the boundary measure `σ_{n, κ}`, complete orthogonal Laurent basis `ℒ_n`,
exact `L^p(bℍ_n)` boundedness range `((2n - 1)/n, (2n - 1)/(n - 1))`, refutation of the naive
`((2n - 1)/(2n - 2), 2n - 1)` heuristic for all `n ≥ 3`, sharp two-sided endpoint blow-up rate
`|p_±(n) - p|^{-(n - 1)/(2n - 1)}`, Lorentz `L^{p_-(n), 1} → L^{p_-(n)}` endpoint bound, and
critical Zygmund–Orlicz threshold `β_crit(n) = (n - 1)/n` on the topological boundary `bℍ_n` of the
`n`-dimensional iterated Hartogs triangle
`ℍ_n = {(z_0, ..., z_{n-1}) ∈ ℂ^n : |z_0| < |z_1| < ... < |z_{n-1}| < 1}` (`n ≥ 2`), valid for all
positive face weights `κ : Fin n → ℝ` (simultaneously covering both the slice convention `κ ≡ 1` and
exact `(2n - 1)`-dimensional Euclidean Hausdorff hypersurface measure `κ = (√2, ..., √2, 1)`).
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal BigOperators Topology ComplexConjugate

namespace HartogsSzegoParity

/-! ## 1. Fubini Product-Integration Helpers on `Measure.pi` (`Fin n → ℝ`) -/

/-- Exact Fubini `lintegral` factorization of a coordinatewise product over `Measure.pi`. -/
theorem lintegral_pi_prod : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
    ∫⁻ x, (∏ i : Fin n, g i (x i)) ∂(Measure.pi μ) = ∏ i : Fin n, ∫⁻ t, g i t ∂(μ i)
  | 0, μ, _, g, _ => by
      simp
  | n + 1, μ, _, g, hg => by
      let i₀ : Fin (n + 1) := 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀
      have he : MeasurePreserving e (Measure.pi μ)
          ((μ i₀).prod (Measure.pi fun j : Fin n => μ (i₀.succAbove j))) :=
        measurePreserving_piFinSuccAbove μ i₀
      let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p => g i₀ p.1 * ∏ j : Fin n, g (i₀.succAbove j) (p.2 j)
      have hpt : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), g i (x i)) = fun x => F (e x) := by
        ext x
        rw [Fin.prod_univ_succAbove _ i₀]
        rfl
      have hm2 : Measurable fun y : Fin n → ℝ => ∏ j : Fin n, g (i₀.succAbove j) (y j) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hg (i₀.succAbove j)).comp (measurable_pi_apply j)
      rw [hpt, he.lintegral_comp_emb e.measurableEmbedding F,
        lintegral_prod_mul (hg i₀).aemeasurable hm2.aemeasurable,
        lintegral_pi_prod (fun j => μ (i₀.succAbove j)) (fun j => g (i₀.succAbove j))
          (fun j => hg (i₀.succAbove j)),
        Fin.prod_univ_succAbove _ i₀]

/-- Exact Fubini Bochner `integral` factorization of a coordinatewise complex product over
`Measure.pi`. -/
theorem integral_pi_prod : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (g : Fin n → ℝ → ℂ),
    ∫ x, (∏ i : Fin n, g i (x i)) ∂(Measure.pi μ) = ∏ i : Fin n, ∫ t, g i t ∂(μ i)
  | 0, μ, _, g => by
      have huniv : (Measure.pi μ).real Set.univ = 1 := by
        simp [Measure.real]
      simp [huniv]
  | n + 1, μ, _, g => by
      let i₀ : Fin (n + 1) := 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀
      have he : MeasurePreserving e (Measure.pi μ)
          ((μ i₀).prod (Measure.pi fun j : Fin n => μ (i₀.succAbove j))) :=
        measurePreserving_piFinSuccAbove μ i₀
      let g₁ : ℝ → ℂ := g i₀
      let g₂ : (Fin n → ℝ) → ℂ := fun y => ∏ j : Fin n, g (i₀.succAbove j) (y j)
      let F : ℝ × (Fin n → ℝ) → ℂ := fun p => g₁ p.1 * g₂ p.2
      have hpt : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), g i (x i)) = fun x => F (e x) := by
        ext x
        rw [Fin.prod_univ_succAbove _ i₀]
        rfl
      rw [hpt, MeasurePreserving.integral_comp' he F]
      dsimp only [F]
      rw [MeasureTheory.integral_prod_mul g₁ g₂]
      dsimp only [g₁, g₂]
      rw [integral_pi_prod (fun j => μ (i₀.succAbove j)) (fun j => g (i₀.succAbove j)),
        Fin.prod_univ_succAbove _ i₀]

/-- Every real power `r^α` has strictly positive `lintegral` on `(0, 1)`. -/
theorem lintegral_Ioo_zero_one_rpow_pos (α : ℝ) :
    0 < ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ α) := by
  rcases lt_or_ge (-1 : ℝ) α with hgt | hle
  · rw [(lintegral_Ioo_zero_one_rpow (α := α)).1 hgt]
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by linarith))
  · rw [(lintegral_Ioo_zero_one_rpow (α := α)).2 hle]
    exact ENNReal.zero_lt_top

/-- In `ℝ≥0∞`, a finite product of strictly positive factors equals `⊤` if at least one factor is `⊤`. -/
private theorem finset_prod_eq_top_of_mem_top {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ≥0∞} (hpos : ∀ i ∈ s, 0 < f i) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    (∏ i ∈ s, f i) = ⊤ := by
  rw [← Finset.insert_erase hi₀, Finset.prod_insert (Finset.notMem_erase i₀ s), htop]
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    CanonicallyOrderedAdd.prod_pos.mpr fun i hi => hpos i (Finset.mem_of_mem_erase hi)
  exact ENNReal.top_mul hrest_pos.ne'

private theorem restrict_absolutelyContinuous' {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) : μ.restrict s ≪ μ :=
  Measure.AbsolutelyContinuous.mk fun _ ht h0 => by
    rw [Measure.restrict_apply ht]
    exact measure_mono_null Set.inter_subset_left h0

private theorem finset_single_le_sum_ennreal {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ≥0∞) {a : ι} (ha : a ∈ s) :
    f a ≤ ∑ i ∈ s, f i :=
  Finset.single_le_sum (f := f) (fun _ _ => bot_le) ha

private theorem finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hag
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        hs0 (ha0.trans hag)

private theorem finset_prod_le_one_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  refine (finset_prod_le_prod_real s hf0 hf1).trans_eq ?_
  simp

private theorem finset_one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ} (hf1 : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have h := finset_prod_le_prod_real s (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf1
  simpa using h

private theorem measure_finset_sum_apply {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i₀ t hi₀ ih =>
      rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, Measure.coe_add, Pi.add_apply, ih]

private theorem measure_le_finset_sum {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {a : ι} (ha : a ∈ s) :
    μ a ≤ ∑ i ∈ s, μ i :=
  Measure.le_iff.mpr fun t _ => by
    rw [measure_finset_sum_apply]
    exact finset_single_le_sum_ennreal s (fun i => μ i t) ha

private theorem ae_finset_sum_of_forall {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) {p : α → Prop}
    (h : ∀ i ∈ t, ∀ᵐ x ∂(μ i), p x) :
    ∀ᵐ x ∂(∑ i ∈ t, μ i), p x := by
  rw [ae_iff, measure_finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi => ae_iff.mp (h i hi)

private theorem measurableSet_const_prop {α : Type*} [MeasurableSpace α] (P : Prop) :
    MeasurableSet {x : α | P} := by
  by_cases h : P <;> simp [h]

private theorem measurableSet_forall_fin {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : Fin n → α → Prop} (hP : ∀ j : Fin n, MeasurableSet {x : α | P j x}) :
    MeasurableSet {x : α | ∀ j : Fin n, P j x} := by
  have heq : {x : α | ∀ j : Fin n, P j x} = ⋂ j : Fin n, {x : α | P j x} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter hP

private theorem enorm_mul_star_eq' (z w : ℂ) : ‖z * star w‖ₑ = ‖z‖ₑ * ‖w‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_star,
    ENNReal.ofReal_mul (norm_nonneg z)]

/-! ## 2. Exponents, Bulk Bergman Comparison, & Refutation of Naive `(2n - 1)` Heuristic -/

/-- Lower Szegő `L^p` endpoint `p_-(n) = (2n - 1) / n` on `bℍ_n`. -/
def iteratedPMinus (n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 1) / (n : ℝ)

/-- Upper Szegő `L^p` endpoint `p_+(n) = (2n - 1) / (n - 1)` on `bℍ_n`. -/
def iteratedPPlus (n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)

/-- Endpoint operator-norm blow-up exponent `(n - 1) / (2n - 1) = 1 / p_+(n)` on `bℍ_n`. -/
def iteratedBlowupExp (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)

/-- Critical Zygmund–Orlicz exponent `β_crit(n) = p_-(n) - 1 = (n - 1) / n` at `p = p_-(n)`. -/
def iteratedBetaCrit (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / (n : ℝ)

/-- **Unconditional Exponent Identities, Bergman Inclusion, Power-Weight Equivalence, and Refutation
of the Naive `(2n - 1)` Heuristic:**
1. For all `n ≥ 2`: `1 < p_-(n) < 2 < p_+(n)`, `p_-(n)` and `p_+(n)` are Hölder conjugates,
   `(p_-(n), p_+(n))` lies strictly inside the bulk Bergman range `(2n/(n+1), 2n/(n-1))`, and
   `p ∈ (p_-(n), p_+(n))` is equivalent to the simultaneous Muckenhoupt/Hardy condition
   `-1 < -(m : ℝ)(p - 2) < p - 1` across all `1 ≤ m ≤ n - 1` (`eq. (3.9)`).
2. At `n = 2`, `(p_-(2), p_+(2)) = (3/2, 3)` with blow-up `1/3` and `β_crit(2) = 1/2`.
3. For every `n ≥ 3`, `(p_-(n), p_+(n))` is strictly narrower than the naive boundary heuristic
   `((2n - 1)/(2n - 2), 2n - 1)`. -/
theorem iteratedHartogs_exponents_and_naive_refutation :
    (∀ {n : ℕ}, 2 ≤ n →
      (1 < iteratedPMinus n ∧ iteratedPMinus n < 2 ∧ 2 < iteratedPPlus n) ∧
      iteratedPMinus n = iteratedPPlus n / (iteratedPPlus n - 1) ∧
      1 / iteratedPPlus n = iteratedBlowupExp n ∧
      (iteratedPMinus n - 1 = iteratedBetaCrit n ∧
        1 / (iteratedPPlus n - 1) = iteratedBetaCrit n) ∧
      (2 * (n : ℝ) / ((n : ℝ) + 1) < iteratedPMinus n ∧
        iteratedPPlus n < 2 * (n : ℝ) / ((n : ℝ) - 1)) ∧
      (∀ {p : ℝ}, 1 < p →
        ((∀ m : Fin n, 1 ≤ m.1 → -1 < -(m.1 : ℝ) * (p - 2) ∧ -(m.1 : ℝ) * (p - 2) < p - 1) ↔
          (iteratedPMinus n < p ∧ p < iteratedPPlus n)))) ∧
    (iteratedPMinus 2 = 3 / 2 ∧ iteratedPPlus 2 = 3 ∧
      iteratedBlowupExp 2 = 1 / 3 ∧ iteratedBetaCrit 2 = 1 / 2) ∧
    (∀ {n : ℕ}, 3 ≤ n →
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2) < iteratedPMinus n ∧
        iteratedPPlus n < 2 * (n : ℝ) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hp_m_gt1 : 1 < iteratedPMinus n := by
      unfold iteratedPMinus; rw [one_lt_div hn_pos]; linarith
    have hp_m_lt2 : iteratedPMinus n < 2 := by
      unfold iteratedPMinus; rw [div_lt_iff₀ hn_pos]; linarith
    have hp_p_gt2 : 2 < iteratedPPlus n := by
      unfold iteratedPPlus; rw [lt_div_iff₀ hnm1_pos]; linarith
    have hppm1_pos : 0 < iteratedPPlus n - 1 := by linarith
    have hsub_pp : iteratedPPlus n - 1 = (n : ℝ) / ((n : ℝ) - 1) := by
      unfold iteratedPPlus
      rw [eq_div_iff hnm1_pos.ne', sub_mul, div_mul_cancel₀ _ hnm1_pos.ne']
      ring
    refine ⟨⟨hp_m_gt1, hp_m_lt2, hp_p_gt2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eq_div_iff hppm1_pos.ne', hsub_pp]
      unfold iteratedPMinus iteratedPPlus
      calc
        ((2 * (n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1))
            = ((2 * (n : ℝ) - 1) / ((n : ℝ) - 1)) * ((n : ℝ) / (n : ℝ)) := by ring
        _ = (2 * (n : ℝ) - 1) / ((n : ℝ) - 1) := by rw [div_self hn_pos.ne', mul_one]
    · unfold iteratedPPlus iteratedBlowupExp
      field_simp [hnm1_pos.ne', h2n1_pos.ne']
    · constructor
      · unfold iteratedPMinus iteratedBetaCrit
        field_simp [hn_pos.ne']; ring
      · rw [hsub_pp, one_div_div]
        rfl
    · constructor
      · unfold iteratedPMinus
        rw [div_lt_div_iff₀ (by linarith) hn_pos]; nlinarith
      · unfold iteratedPPlus
        rw [div_lt_div_iff₀ hnm1_pos hnm1_pos]; linarith
    · intro p hp1
      constructor
      · intro hall
        let m_top : Fin n := ⟨n - 1, by omega⟩
        have hm1 : 1 ≤ m_top.1 := by dsimp [m_top]; omega
        have htop := hall m_top hm1
        have hm_cast : (m_top.1 : ℝ) = (n : ℝ) - 1 := by
          dsimp [m_top]; rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hm_cast] at htop
        constructor
        · unfold iteratedPMinus
          rw [div_lt_iff₀ hn_pos]; nlinarith [htop.2]
        · unfold iteratedPPlus
          rw [lt_div_iff₀ hnm1_pos]; nlinarith [htop.1]
      · rintro ⟨hp_lo, hp_hi⟩ m hm1
        have hm_ge1 : (1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast hm1
        have hm_le : (m.1 : ℝ) ≤ (n : ℝ) - 1 := by
          have hlt : m.1 ≤ n - 1 := by omega
          have hr : (m.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at hr
        unfold iteratedPMinus at hp_lo
        unfold iteratedPPlus at hp_hi
        rw [div_lt_iff₀ hn_pos] at hp_lo
        rw [lt_div_iff₀ hnm1_pos] at hp_hi
        rcases le_or_gt 2 p with hp2 | hp2
        · constructor
          · have hprod_le : (m.1 : ℝ) * (p - 2) ≤ ((n : ℝ) - 1) * (p - 2) :=
              mul_le_mul_of_nonneg_right hm_le (by linarith)
            nlinarith
          · have hnonpos : -(m.1 : ℝ) * (p - 2) ≤ 0 := by nlinarith
            linarith
        · constructor
          · have hpos : 0 < -(m.1 : ℝ) * (p - 2) := by nlinarith
            linarith
          · have hprod_le : (m.1 : ℝ) * (2 - p) ≤ ((n : ℝ) - 1) * (2 - p) :=
              mul_le_mul_of_nonneg_right hm_le (by linarith)
            nlinarith
  · unfold iteratedPMinus iteratedPPlus iteratedBlowupExp iteratedBetaCrit
    norm_num
  · intro n hn3
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    constructor
    · unfold iteratedPMinus
      rw [div_lt_div_iff₀ (by linarith) hn_pos]; nlinarith
    · unfold iteratedPPlus
      rw [div_lt_iff₀ hnm1_pos]; nlinarith

/-! ## 3. Concrete `(2n - 1)`-Dimensional Boundary Measure `σ_{n, κ}` on `bℍ_n ⊂ (Fin n → ℂ)` -/

/-- Slice-convention face weights `κ = (1, ..., 1)` extending Choi–Koenig (2026), eq. (2). -/
def iteratedKappaSlice (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

/-- Exact `(2n - 1)`-dimensional Euclidean Hausdorff hypersurface face weights
`κ_ℓ = √2` (`0 ≤ ℓ < n - 1`) and `κ_{n-1} = 1`. -/
def iteratedKappaEuclid (n : ℕ) : Fin n → ℝ :=
  fun ℓ => if ℓ.1 + 1 < n then Real.sqrt 2 else 1

/-- Radial parameter product measure on `(0, 1)^n`. -/
def iteratedRadMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Ioo (0 : ℝ) 1)

/-- Angular parameter product measure on `(-π, π)^n`. -/
def iteratedAngMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Ioo (-Real.pi) Real.pi)

instance isFiniteMeasure_iteratedRadMeasure (n : ℕ) : IsFiniteMeasure (iteratedRadMeasure n) := by
  unfold iteratedRadMeasure; infer_instance

instance isFiniteMeasure_iteratedAngMeasure (n : ℕ) : IsFiniteMeasure (iteratedAngMeasure n) := by
  unfold iteratedAngMeasure; infer_instance

/-- Monoidal blow-up radius `R_{ℓ, j}(r) = ∏_{m ≥ j, m ≠ ℓ} r_m` on face `F_{ℓ+1}` (`0 ≤ ℓ < n`). -/
def iteratedFaceRadius {n : ℕ} (ℓ : Fin n) (r : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin n => j ≤ m), (if m = ℓ then 1 else r m)

/-- Continuous polar parametrization `(r, θ) ↦ (R_{ℓ, j}(r) e^{i θ_j})_{j : Fin n}` of face `F_{ℓ+1}`. -/
def iteratedParamFace (n : ℕ) (ℓ : Fin n) (x : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℂ :=
  fun j => (iteratedFaceRadius ℓ x.1 j : ℂ) * Complex.exp ((x.2 j : ℂ) * Complex.I)

theorem continuous_iteratedFaceRadius {n : ℕ} (ℓ j : Fin n) :
    Continuous (fun r : Fin n → ℝ => iteratedFaceRadius ℓ r j) := by
  have h : ∀ s : Finset (Fin n),
      Continuous (fun r : Fin n → ℝ => ∏ m ∈ s, (if m = ℓ then (1 : ℝ) else r m)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert m s hm ih =>
        have hm_c : Continuous (fun r : Fin n → ℝ => if m = ℓ then (1 : ℝ) else r m) := by
          by_cases hml : m = ℓ
          · simp [hml]; exact continuous_const
          · simp [hml]; exact continuous_apply m
        have hpt : (fun r : Fin n → ℝ => ∏ m' ∈ insert m s, (if m' = ℓ then (1 : ℝ) else r m')) =
            (fun r => if m = ℓ then (1 : ℝ) else r m) *
              (fun r => ∏ m' ∈ s, (if m' = ℓ then (1 : ℝ) else r m')) := by
          ext r; simp [Finset.prod_insert hm]
        rw [hpt]; exact hm_c.mul ih
  exact h _

theorem continuous_iteratedParamFace (n : ℕ) (ℓ : Fin n) : Continuous (iteratedParamFace n ℓ) := by
  unfold iteratedParamFace
  refine continuous_pi fun j => ?_
  have h1 : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => (iteratedFaceRadius ℓ x.1 j : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_iteratedFaceRadius ℓ j).comp continuous_fst)
  have h2 : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => Complex.exp ((x.2 j : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).mul continuous_const)
  exact h1.mul h2

/-- Monoidal radial Jacobian density `w_{n, κ, ℓ}(r)` (`eq. (3.7)`). -/
def iteratedFaceWeight {n : ℕ} (κ : Fin n → ℝ) (ℓ : Fin n) (r : Fin n → ℝ) : ℝ :=
  κ ℓ * ∏ m : Fin n,
    if m < ℓ then (r m) ^ (2 * m.1 + 1)
    else if ℓ < m then (r m) ^ (2 * m.1)
    else 1

theorem measurable_iteratedFaceWeight {n : ℕ} (κ : Fin n → ℝ) (ℓ : Fin n) :
    Measurable (iteratedFaceWeight κ ℓ) := by
  have h : ∀ s : Finset (Fin n), Measurable (fun r : Fin n → ℝ =>
      ∏ m ∈ s,
        if m < ℓ then (r m) ^ (2 * m.1 + 1)
        else if ℓ < m then (r m) ^ (2 * m.1)
        else (1 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact measurable_const
    | @insert m s hm ih =>
        have hm1 : Measurable (fun r : Fin n → ℝ =>
            if m < ℓ then (r m) ^ (2 * m.1 + 1)
            else if ℓ < m then (r m) ^ (2 * m.1)
            else (1 : ℝ)) := by
          split_ifs
          · exact (measurable_pi_apply m).pow_const _
          · exact (measurable_pi_apply m).pow_const _
          · exact measurable_const
        have hpt : (fun r : Fin n → ℝ => ∏ m' ∈ insert m s,
              if m' < ℓ then (r m') ^ (2 * m'.1 + 1)
              else if ℓ < m' then (r m') ^ (2 * m'.1) else (1 : ℝ)) =
            (fun r => if m < ℓ then (r m) ^ (2 * m.1 + 1)
              else if ℓ < m then (r m) ^ (2 * m.1) else (1 : ℝ)) *
            (fun r => ∏ m' ∈ s,
              if m' < ℓ then (r m') ^ (2 * m'.1 + 1)
              else if ℓ < m' then (r m') ^ (2 * m'.1) else (1 : ℝ)) := by
          ext r; simp [Finset.prod_insert hm]
        rw [hpt]; exact hm1.mul ih
  exact measurable_const.mul (h Finset.univ)

/-- Weighted parameter measure on `(0, 1)^n × (-π, π)^n` for face `F_{ℓ+1}`. -/
def iteratedBaseMeasure (n : ℕ) (κ : Fin n → ℝ) (ℓ : Fin n) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((iteratedRadMeasure n).prod (iteratedAngMeasure n)).withDensity
    (fun x => ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1))

/-- Pushforward `(2n - 1)`-dimensional face measure `dσ_{n, κ}|_{F_{ℓ+1}}` on `Fin n → ℂ`. -/
def iteratedFaceMeasure (n : ℕ) (κ : Fin n → ℝ) (ℓ : Fin n) : Measure (Fin n → ℂ) :=
  Measure.map (iteratedParamFace n ℓ) (iteratedBaseMeasure n κ ℓ)

/-- Full topological boundary measure `σ_{n, κ} = ∑_{ℓ : Fin n} σ_{n, κ}|_{F_{ℓ+1}}` on `bℍ_n ⊂ ℂ^n`. -/
def iteratedHartogsMeasure (n : ℕ) (κ : Fin n → ℝ) : Measure (Fin n → ℂ) :=
  ∑ ℓ : Fin n, iteratedFaceMeasure n κ ℓ

/-- Almost-everywhere membership of radial coordinates in `(0, 1)^n`. -/
theorem ae_iteratedRadMeasure_mem_Ioo :
    ∀ n : ℕ, ∀ᵐ r ∂(iteratedRadMeasure n), ∀ m : Fin n, r m ∈ Ioo (0 : ℝ) 1
  | 0 => Filter.Eventually.of_forall fun _ m => Fin.elim0 m
  | d + 1 => by
      rw [Filter.eventually_all]
      intro m
      unfold iteratedRadMeasure
      let μ₀ : Fin (d + 1) → Measure ℝ := fun _ => volume.restrict (Ioo (0 : ℝ) 1)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) m
      have he : MeasurePreserving e (Measure.pi μ₀)
          ((μ₀ m).prod (Measure.pi fun j : Fin d => μ₀ (m.succAbove j))) :=
        measurePreserving_piFinSuccAbove μ₀ m
      have hae1 : ∀ᵐ p ∂((μ₀ m).prod (Measure.pi fun j : Fin d => μ₀ (m.succAbove j))),
          p.1 ∈ Ioo (0 : ℝ) 1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioo)
      have hae2 := QuasiMeasurePreserving.ae he.quasiMeasurePreserving hae1
      filter_upwards [hae2] with r hr
      simpa [e] using hr

theorem isFiniteMeasure_iteratedFaceMeasure {n : ℕ} {κ : Fin n → ℝ} (ℓ : Fin n) :
    IsFiniteMeasure (iteratedFaceMeasure n κ ℓ) := by
  unfold iteratedFaceMeasure iteratedBaseMeasure
  refine ⟨?_⟩
  rw [Measure.map_apply (continuous_iteratedParamFace n ℓ).measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set B : ℝ := max 0 (κ ℓ) + 1
  have hle : ∫⁻ x, ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1)
      ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) ≤
      ∫⁻ _x, ENNReal.ofReal B ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) := by
    have hprod_le : ∀ᵐ r ∂(iteratedRadMeasure n),
        (∏ m : Fin n,
          if m < ℓ then (r m) ^ (2 * m.1 + 1)
          else if ℓ < m then (r m) ^ (2 * m.1)
          else (1 : ℝ)) ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_iteratedRadMeasure_mem_Ioo n] with r hr
      refine ⟨Finset.prod_nonneg fun m _ => ?_,
        finset_prod_le_one_real _ (fun m _ => ?_) fun m _ => ?_⟩
      · split_ifs
        · exact pow_nonneg (hr m).1.le _
        · exact pow_nonneg (hr m).1.le _
        · exact zero_le_one
      · split_ifs
        · exact pow_nonneg (hr m).1.le _
        · exact pow_nonneg (hr m).1.le _
        · exact zero_le_one
      · split_ifs
        · exact pow_le_one₀ (hr m).1.le (hr m).2.le
        · exact pow_le_one₀ (hr m).1.le (hr m).2.le
        · exact le_rfl
    have hae_pair : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)),
        ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1) ≤ ENNReal.ofReal B := by
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hprod_le]
        with x hx
      apply ENNReal.ofReal_le_ofReal
      unfold iteratedFaceWeight
      rcases le_or_gt (κ ℓ) 0 with hκ | hκ
      · have hnonpos : κ ℓ * _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ hx.1
        dsimp [B]; linarith [le_max_left 0 (κ ℓ)]
      · calc
          κ ℓ * _ ≤ κ ℓ * 1 := mul_le_mul_of_nonneg_left hx.2 hκ.le
          _ ≤ B := by dsimp [B]; linarith [le_max_right 0 (κ ℓ)]
    exact lintegral_mono_ae hae_pair
  refine hle.trans_lt ?_
  simp only [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance instIsFiniteMeasure_iteratedFaceMeasure (n : ℕ) (κ : Fin n → ℝ) (ℓ : Fin n) :
    IsFiniteMeasure (iteratedFaceMeasure n κ ℓ) :=
  isFiniteMeasure_iteratedFaceMeasure ℓ

instance instIsFiniteMeasure_iteratedHartogsMeasure (n : ℕ) (κ : Fin n → ℝ) :
    IsFiniteMeasure (iteratedHartogsMeasure n κ) := by
  unfold iteratedHartogsMeasure; infer_instance

/-- **Exact Face-Landing Geometry of `iteratedParamFace` on `bℍ_n` (`eq. (3.1)`):**
For `r ∈ (0, 1)^n` and `z = iteratedParamFace n ℓ (r, θ)`:
1. Every coordinate is non-vanishing with `0 < ‖z j‖ ≤ 1`,
2. Adjacent ratio identity: for `j.1 + 1 < n`, `‖z j‖ = (if j = ℓ then 1 else r j) * ‖z ⟨j.1 + 1, ...⟩‖`,
   so `‖z ℓ‖ = ‖z ⟨ℓ.1 + 1, ...⟩‖ < 1` when `ℓ.1 + 1 < n` (`interior diagonal face F_{ℓ+1}`),
   `‖z ℓ‖ = 1` when `ℓ.1 + 1 = n` (`top face F_n`), and `‖z j‖ < ‖z ⟨j.1 + 1, ...⟩‖` for all `j ≠ ℓ`. -/
theorem iteratedParamFace_geometry {n : ℕ} (ℓ : Fin n) {r θ : Fin n → ℝ}
    (hr : ∀ m : Fin n, r m ∈ Ioo (0 : ℝ) 1) :
    let z := iteratedParamFace n ℓ (r, θ)
    (∀ j : Fin n, ‖z j‖ = iteratedFaceRadius ℓ r j ∧ 0 < ‖z j‖ ∧ ‖z j‖ ≤ 1) ∧
    (∀ (j : Fin n) (hjn : j.1 + 1 < n),
      ‖z j‖ = (if j = ℓ then 1 else r j) * ‖z ⟨j.1 + 1, hjn⟩‖ ∧
        (j = ℓ → ‖z j‖ = ‖z ⟨j.1 + 1, hjn⟩‖ ∧ ‖z j‖ < 1) ∧
        (j ≠ ℓ → ‖z j‖ < ‖z ⟨j.1 + 1, hjn⟩‖)) ∧
    (∀ htop : ℓ.1 + 1 = n, ‖z ℓ‖ = 1) := by
  intro z
  have hrad_pos_le : ∀ j : Fin n, 0 < iteratedFaceRadius ℓ r j ∧ iteratedFaceRadius ℓ r j ≤ 1 := by
    intro j
    unfold iteratedFaceRadius
    refine ⟨Finset.prod_pos fun m _ => ?_,
      finset_prod_le_one_real _ (fun m _ => ?_) fun m _ => ?_⟩
    · split_ifs; exact zero_lt_one; exact (hr m).1
    · split_ifs; exact zero_le_one; exact (hr m).1.le
    · split_ifs; exact le_rfl; exact (hr m).2.le
  have hnorm_eq : ∀ j : Fin n, ‖z j‖ = iteratedFaceRadius ℓ r j := by
    intro j
    dsimp [z, iteratedParamFace]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrad_pos_le j).1,
      norm_exp_ofReal_mul_I, mul_one]
  refine ⟨fun j => ⟨hnorm_eq j, by rw [hnorm_eq j]; exact (hrad_pos_le j).1,
      by rw [hnorm_eq j]; exact (hrad_pos_le j).2⟩, ?_, ?_⟩
  · intro j hjn
    let j1 : Fin n := ⟨j.1 + 1, hjn⟩
    have hsplit : Finset.univ.filter (fun m : Fin n => j ≤ m) =
        insert j (Finset.univ.filter (fun m : Fin n => j1 ≤ m)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, j1]
      omega
    have hnot : j ∉ Finset.univ.filter (fun m : Fin n => j1 ≤ m) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j1]; omega
    have hstep : ‖z j‖ = (if j = ℓ then 1 else r j) * ‖z j1‖ := by
      rw [hnorm_eq j, hnorm_eq j1]
      unfold iteratedFaceRadius
      rw [hsplit, Finset.prod_insert hnot]
    refine ⟨hstep, fun hjeq => ?_, fun hjne => ?_⟩
    · subst hjeq
      simp only [↓reduceIte, one_mul] at hstep
      refine ⟨hstep, ?_⟩
      let m_top : Fin n := ⟨n - 1, by omega⟩
      have hm_in : m_top ∈ Finset.univ.filter (fun m : Fin n => j ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, m_top]; omega
      have hm_ne : m_top ≠ j := by
        intro hc; have := congrArg Fin.val hc; dsimp [m_top] at this; omega
      rw [hnorm_eq j]
      unfold iteratedFaceRadius
      rw [← Finset.insert_erase hm_in, Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only [hm_ne, ↓reduceIte]
      have hrest_le1 : ∏ m ∈ (Finset.univ.filter (fun m : Fin n => j ≤ m)).erase m_top,
          (if m = j then 1 else r m) ≤ 1 := by
        refine finset_prod_le_one_real _ (fun m _ => ?_) fun m _ => ?_
        · split_ifs; exact zero_le_one; exact (hr m).1.le
        · split_ifs; exact le_rfl; exact (hr m).2.le
      have hrest_nn : 0 ≤ ∏ m ∈ (Finset.univ.filter (fun m : Fin n => j ≤ m)).erase m_top,
          (if m = j then 1 else r m) := by
        refine Finset.prod_nonneg fun m _ => ?_
        split_ifs; exact zero_le_one; exact (hr m).1.le
      nlinarith [(hr m_top).1, (hr m_top).2]
    · rw [hstep, if_neg hjne]
      have hz1_pos : 0 < ‖z j1‖ := by rw [hnorm_eq j1]; exact (hrad_pos_le j1).1
      nlinarith [(hr j).2]
  · intro htop
    rw [hnorm_eq ℓ]
    unfold iteratedFaceRadius
    have hsingleton : Finset.univ.filter (fun m : Fin n => ℓ ≤ m) = {ℓ} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      have hm_lt := m.2
      omega
    rw [hsingleton, Finset.prod_singleton, if_pos rfl]

/-- Global measure commensurability between slice measure `κ ≡ 1` and exact Euclidean Hausdorff
hypersurface measure `κ = (√2, ..., √2, 1)` on `bℍ_n`:
`σ_{n, slice} ≤ σ_{n, euclid} ≤ √2 • σ_{n, slice}`. -/
theorem iteratedHartogs_measure_commensurable (n : ℕ) :
    iteratedHartogsMeasure n (iteratedKappaSlice n) ≤
        iteratedHartogsMeasure n (iteratedKappaEuclid n) ∧
      iteratedHartogsMeasure n (iteratedKappaEuclid n) ≤
        ENNReal.ofReal (Real.sqrt 2) • iteratedHartogsMeasure n (iteratedKappaSlice n) := by
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hface_lo : ∀ ℓ : Fin n,
      iteratedFaceMeasure n (iteratedKappaSlice n) ℓ ≤
        iteratedFaceMeasure n (iteratedKappaEuclid n) ℓ := by
    intro ℓ
    refine Measure.le_iff.mpr fun s hs => ?_
    unfold iteratedFaceMeasure iteratedBaseMeasure
    have hpre := (continuous_iteratedParamFace n ℓ).measurable hs
    rw [Measure.map_apply (continuous_iteratedParamFace n ℓ).measurable hs,
      Measure.map_apply (continuous_iteratedParamFace n ℓ).measurable hs,
      withDensity_apply _ hpre, withDensity_apply _ hpre]
    have hae : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)).restrict
        (iteratedParamFace n ℓ ⁻¹' s),
        ENNReal.ofReal (iteratedFaceWeight (iteratedKappaSlice n) ℓ x.1) ≤
          ENNReal.ofReal (iteratedFaceWeight (iteratedKappaEuclid n) ℓ x.1) := by
      filter_upwards [ae_restrict_of_ae
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_iteratedRadMeasure_mem_Ioo n))] with x hx
      apply ENNReal.ofReal_le_ofReal
      unfold iteratedFaceWeight iteratedKappaSlice iteratedKappaEuclid
      have hprod_nn : 0 ≤ ∏ m : Fin n,
          (if m < ℓ then (x.1 m) ^ (2 * m.1 + 1)
           else if ℓ < m then (x.1 m) ^ (2 * m.1) else 1) := by
        refine Finset.prod_nonneg fun m _ => ?_
        split_ifs
        · exact pow_nonneg (hx m).1.le _
        · exact pow_nonneg (hx m).1.le _
        · exact zero_le_one
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      split_ifs
      · exact hsq2_ge1
      · exact le_rfl
    exact lintegral_mono_ae hae
  have hface_hi : ∀ ℓ : Fin n,
      iteratedFaceMeasure n (iteratedKappaEuclid n) ℓ ≤
        ENNReal.ofReal (Real.sqrt 2) • iteratedFaceMeasure n (iteratedKappaSlice n) ℓ := by
    intro ℓ
    refine Measure.le_iff.mpr fun s hs => ?_
    unfold iteratedFaceMeasure iteratedBaseMeasure
    have hpre := (continuous_iteratedParamFace n ℓ).measurable hs
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_iteratedParamFace n ℓ).measurable hs,
      Measure.map_apply (continuous_iteratedParamFace n ℓ).measurable hs,
      withDensity_apply _ hpre, withDensity_apply _ hpre,
      ← lintegral_const_mul _
        (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
            ENNReal.ofReal (iteratedFaceWeight (iteratedKappaSlice n) ℓ a.1) from
          ((measurable_iteratedFaceWeight _ ℓ).comp measurable_fst).ennreal_ofReal)]
    have hae : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)).restrict
        (iteratedParamFace n ℓ ⁻¹' s),
        ENNReal.ofReal (iteratedFaceWeight (iteratedKappaEuclid n) ℓ x.1) ≤
          ENNReal.ofReal (Real.sqrt 2) *
            ENNReal.ofReal (iteratedFaceWeight (iteratedKappaSlice n) ℓ x.1) := by
      filter_upwards [ae_restrict_of_ae
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_iteratedRadMeasure_mem_Ioo n))] with x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold iteratedFaceWeight iteratedKappaSlice iteratedKappaEuclid
      have hprod_nn : 0 ≤ ∏ m : Fin n,
          (if m < ℓ then (x.1 m) ^ (2 * m.1 + 1)
           else if ℓ < m then (x.1 m) ^ (2 * m.1) else 1) := by
        refine Finset.prod_nonneg fun m _ => ?_
        split_ifs
        · exact pow_nonneg (hx m).1.le _
        · exact pow_nonneg (hx m).1.le _
        · exact zero_le_one
      rw [one_mul]
      refine mul_le_mul_of_nonneg_right ?_ hprod_nn
      split_ifs
      · exact le_rfl
      · exact hsq2_ge1
    exact lintegral_mono_ae hae
  constructor
  · refine Measure.le_iff.mpr fun s _ => ?_
    unfold iteratedHartogsMeasure
    rw [measure_finset_sum_apply, measure_finset_sum_apply]
    exact Finset.sum_le_sum fun ℓ _ => hface_lo ℓ s
  · refine Measure.le_iff.mpr fun s _ => ?_
    unfold iteratedHartogsMeasure
    rw [smul_apply, smul_eq_mul, measure_finset_sum_apply, measure_finset_sum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ _ => by simpa only [smul_apply, smul_eq_mul] using hface_hi ℓ s

/-! ## 4. Exact Moment Formula `(3.3)` and Complete Orthogonal Laurent Lattice `ℒ_n` `(3.4)–(3.5)` -/

/-- Double-product Fubini identity transforming `∏_j R_{ℓ, j}(r)^{β_j}` into `∏_{m ≠ ℓ} r_m^{B_m}`. -/
theorem prod_iteratedFaceRadius_rpow {n : ℕ} (ℓ : Fin n) {r : Fin n → ℝ}
    (hr : ∀ m : Fin n, 0 < r m) (β : Fin n → ℝ) :
    (∏ j : Fin n, (iteratedFaceRadius ℓ r j) ^ (β j)) =
      ∏ m : Fin n,
        (if m = ℓ then (1 : ℝ)
         else (r m) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β j)) := by
  let a : Fin n → ℝ := fun m => if m = ℓ then 1 else r m
  have ha_pos : ∀ m : Fin n, 0 < a m := fun m => by
    dsimp [a]; split_ifs; exact zero_lt_one; exact hr m
  have hprod_rpow : ∀ (s : Finset (Fin n)) (b : ℝ),
      (∏ m ∈ s, a m) ^ b = ∏ m ∈ s, (a m) ^ b := by
    intro s b
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | @insert m₀ s hm₀ ih =>
        rw [Finset.prod_insert hm₀,
          Real.mul_rpow (ha_pos m₀).le (Finset.prod_nonneg fun m _ => (ha_pos m).le),
          ih, Finset.prod_insert hm₀]
  have hrpow_sum : ∀ (t : Finset (Fin n)) {x : ℝ}, 0 < x →
      (∏ j ∈ t, x ^ (β j)) = x ^ (∑ j ∈ t, β j) := by
    intro t x hx
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j₀ t hj₀ ih =>
        rw [Finset.prod_insert hj₀, ih, ← Real.rpow_add hx, Finset.sum_insert hj₀]
  calc
    (∏ j : Fin n, (iteratedFaceRadius ℓ r j) ^ (β j))
        = ∏ j : Fin n, ∏ m ∈ Finset.univ.filter (fun m : Fin n => j ≤ m), (a m) ^ (β j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          exact hprod_rpow _ (β j)
    _ = ∏ j : Fin n, ∏ m : Fin n, (if j ≤ m then (a m) ^ (β j) else 1) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_filter]
    _ = ∏ m : Fin n, ∏ j : Fin n, (if j ≤ m then (a m) ^ (β j) else 1) := Finset.prod_comm
    _ = ∏ m : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), (a m) ^ (β j) := by
          refine Finset.prod_congr rfl fun m _ => ?_
          rw [← Finset.prod_filter]
    _ = ∏ m : Fin n, (a m) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β j) := by
          refine Finset.prod_congr rfl fun m _ => hrpow_sum _ (ha_pos m)
    _ = _ := by
          refine Finset.prod_congr rfl fun m _ => ?_
          dsimp [a]; split_ifs
          · exact Real.one_rpow _
          · rfl

/-- Unfolding `lintegral` on `iteratedHartogsMeasure` for radial functions `z ↦ φ(fun j => ‖z j‖)`. -/
theorem lintegral_iteratedHartogsMeasure_radial {n : ℕ} {κ : Fin n → ℝ} (hκ : ∀ ℓ, 0 ≤ κ ℓ)
    {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ (fun j => ‖z j‖) ∂(iteratedHartogsMeasure n κ) =
      ENNReal.ofReal ((2 * Real.pi) ^ n) *
        ∑ ℓ : Fin n, ENNReal.ofReal (κ ℓ) *
          ∫⁻ r, ENNReal.ofReal
              (∏ m : Fin n,
                if m < ℓ then (r m) ^ (2 * m.1 + 1)
                else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
            φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n) := by
  have hm_norm : Measurable (fun z : Fin n → ℂ => fun j : Fin n => ‖z j‖) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j).norm
  have hm_comp : Measurable (fun z : Fin n → ℂ => φ (fun j => ‖z j‖)) := hφ.comp hm_norm
  unfold iteratedHartogsMeasure
  rw [lintegral_finsetSum_measure, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  unfold iteratedFaceMeasure iteratedBaseMeasure
  have hm_rad_vec : Measurable (fun r : Fin n → ℝ => iteratedFaceRadius ℓ r) :=
    measurable_pi_iff.mpr fun j => (continuous_iteratedFaceRadius ℓ j).measurable
  rw [lintegral_map hm_comp (continuous_iteratedParamFace n ℓ).measurable,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1) from
        ((measurable_iteratedFaceWeight κ ℓ).comp measurable_fst).ennreal_ofReal)
      (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
          φ (fun j => ‖iteratedParamFace n ℓ a j‖) from
        hm_comp.comp (continuous_iteratedParamFace n ℓ).measurable)]
  dsimp only [Pi.mul_apply]
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (iteratedFaceWeight κ ℓ r) * φ (iteratedFaceRadius ℓ r)
  have hG_meas : Measurable G :=
    (measurable_iteratedFaceWeight κ ℓ).ennreal_ofReal.mul (hφ.comp hm_rad_vec)
  have hae_eq : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)),
      ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1) *
          φ (fun j => ‖iteratedParamFace n ℓ x j‖) = G x.1 * (1 : ℝ≥0∞) := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_iteratedRadMeasure_mem_Ioo n)] with x hx
    have hpt : (fun j : Fin n => ‖iteratedParamFace n ℓ x j‖) = iteratedFaceRadius ℓ x.1 := by
      ext j
      exact ((iteratedParamFace_geometry ℓ hx (θ := x.2)).1 j).1
    rw [hpt, mul_one]
  rw [lintegral_congr_ae hae_eq,
    lintegral_prod_mul hG_meas.aemeasurable aemeasurable_const]
  have hang_univ : ∫⁻ _θ, (1 : ℝ≥0∞) ∂(iteratedAngMeasure n) =
      ENNReal.ofReal ((2 * Real.pi) ^ n) := by
    rw [lintegral_one]
    unfold iteratedAngMeasure
    rw [Measure.pi_univ]
    have h1d : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ =
        ENNReal.ofReal (2 * Real.pi) := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
    simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) n).symm
  rw [hang_univ]
  have hsplit_κ : ∫⁻ r, G r ∂(iteratedRadMeasure n) =
      ENNReal.ofReal (κ ℓ) *
        ∫⁻ r, ENNReal.ofReal
            (∏ m : Fin n,
              if m < ℓ then (r m) ^ (2 * m.1 + 1)
              else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
          φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n) := by
    have hm_rest : Measurable fun r : Fin n → ℝ =>
        ENNReal.ofReal
          (∏ m : Fin n,
            if m < ℓ then (r m) ^ (2 * m.1 + 1)
            else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
        φ (iteratedFaceRadius ℓ r) := by
      refine ((Finset.measurable_prod Finset.univ fun m _ => ?_).ennreal_ofReal).mul
        (hφ.comp hm_rad_vec)
      split_ifs
      · exact (measurable_pi_apply m).pow_const _
      · exact (measurable_pi_apply m).pow_const _
      · exact measurable_const
    rw [← lintegral_const_mul _ hm_rest]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iteratedRadMeasure_mem_Ioo n] with r _
    dsimp [G, iteratedFaceWeight]
    rw [ENNReal.ofReal_mul (hκ ℓ), mul_assoc]
  rw [hsplit_κ]
  ring

/-- **Theorem 3.1(1) — Exact Radial Moment Formula & Convergence Equivalence (`eq. (3.3)`):**
For every `n ≥ 2`, positive face weights `κ : Fin n → ℝ` (`∀ ℓ, 0 < κ ℓ`), and real exponent
tuple `β : Fin n → ℝ` with partial sums `B(m) = ∑_{j ≤ m} β_j`:
1. `∫⁻ z, ENNReal.ofReal (∏ j, ‖z j‖^{β_j}) ∂σ_{n, κ} < ⊤ ↔ (β_0 + 2 > 0 ∧ ∀ m ≥ 1, B(m) + 2m + 1 > 0)`.
2. When finite, the exact integral equals
   `(2π)^n ∑_{ℓ : Fin n} κ_ℓ (∏_{m < ℓ} 1/(B(m) + 2m + 2)) (∏_{m > ℓ} 1/(B(m) + 2m + 1))`. -/
theorem iteratedHartogs_moment_iff_and_formula {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ) (β : Fin n → ℝ) :
    let B : Fin n → ℝ := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β j
    (∫⁻ z, ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (β j)) ∂(iteratedHartogsMeasure n κ) < ⊤ ↔
      (β ⟨0, by omega⟩ + 2 > 0 ∧ ∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0)) ∧
    ((β ⟨0, by omega⟩ + 2 > 0 ∧ ∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0) →
      ∫⁻ z, ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (β j)) ∂(iteratedHartogsMeasure n κ) =
        ENNReal.ofReal ((2 * Real.pi) ^ n *
          ∑ ℓ : Fin n, κ ℓ *
            ∏ m : Fin n,
              if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
              else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1)
              else 1)) := by
  intro B
  let φ : (Fin n → ℝ) → ℝ≥0∞ := fun R => ENNReal.ofReal (∏ j : Fin n, (R j) ^ (β j))
  have hφ_meas : Measurable φ :=
    (Finset.measurable_prod Finset.univ fun j _ => (measurable_pi_apply j).pow_const (β j)).ennreal_ofReal
  have hbase := lintegral_iteratedHartogsMeasure_radial (fun ℓ => (hκ ℓ).le) hφ_meas
  -- Express each `ℓ`-th radial integral as a 1D product over `m : Fin n`
  have hface_prod : ∀ ℓ : Fin n,
      (∫⁻ r, ENNReal.ofReal
          (∏ m : Fin n,
            if m < ℓ then (r m) ^ (2 * m.1 + 1)
            else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
        φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n)) =
      ∏ m : Fin n,
        (if m < ℓ then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ) + 1))
         else if ℓ < m then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ)))
         else 1) := by
    intro ℓ
    let g_ℓ : Fin n → ℝ → ℝ≥0∞ := fun m t =>
      if m < ℓ then ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ) + 1))
      else if ℓ < m then ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ)))
      else 1
    have hg_meas : ∀ m : Fin n, Measurable (g_ℓ m) := fun m => by
      dsimp [g_ℓ]; split_ifs
      · exact (measurable_id.pow_const _).ennreal_ofReal
      · exact (measurable_id.pow_const _).ennreal_ofReal
      · exact measurable_const
    have hae : ∀ᵐ r ∂(iteratedRadMeasure n),
        ENNReal.ofReal
            (∏ m : Fin n,
              if m < ℓ then (r m) ^ (2 * m.1 + 1)
              else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
          φ (iteratedFaceRadius ℓ r) = ∏ m : Fin n, g_ℓ m (r m) := by
      filter_upwards [ae_iteratedRadMeasure_mem_Ioo n] with r hr
      dsimp [φ, g_ℓ]
      have hpos : ∀ m, 0 < r m := fun m => (hr m).1
      rw [prod_iteratedFaceRadius_rpow ℓ hpos β]
      have hw_nn : 0 ≤ ∏ m : Fin n,
          (if m < ℓ then (r m) ^ (2 * m.1 + 1)
           else if ℓ < m then (r m) ^ (2 * m.1) else 1) := by
        refine Finset.prod_nonneg fun m _ => ?_
        split_ifs
        · exact pow_nonneg (hpos m).le _
        · exact pow_nonneg (hpos m).le _
        · exact zero_le_one
      rw [← ENNReal.ofReal_mul hw_nn, ← Finset.prod_mul_distrib]
      have hterm_nn : ∀ m : Fin n, 0 ≤
          (if m < ℓ then (r m) ^ (2 * m.1 + 1)
           else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
          (if m = ℓ then 1 else (r m) ^ (B m)) := fun m => by
        refine mul_nonneg ?_ ?_
        · split_ifs
          · exact pow_nonneg (hpos m).le _
          · exact pow_nonneg (hpos m).le _
          · exact zero_le_one
        · split_ifs
          · exact zero_le_one
          · exact Real.rpow_nonneg (hpos m).le _
      have hofReal_prod : ∀ s : Finset (Fin n),
          ENNReal.ofReal (∏ m ∈ s,
            (if m < ℓ then (r m) ^ (2 * m.1 + 1)
             else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
            (if m = ℓ then 1 else (r m) ^ (B m))) =
          ∏ m ∈ s, ENNReal.ofReal
            ((if m < ℓ then (r m) ^ (2 * m.1 + 1)
              else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
             (if m = ℓ then 1 else (r m) ^ (B m))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m₀ s hm₀ ih =>
            rw [Finset.prod_insert hm₀,
              ENNReal.ofReal_mul (hterm_nn m₀), ih, Finset.prod_insert hm₀]
      rw [hofReal_prod Finset.univ]
      refine Finset.prod_congr rfl fun m _ => ?_
      rcases lt_trichotomy m ℓ with hlt | rfl | hgt
      · have hne : m ≠ ℓ := ne_of_lt hlt
        simp only [hlt, ↓reduceIte, hne]
        congr 1
        rw [← Real.rpow_natCast (r m) (2 * m.1 + 1), ← Real.rpow_add (hpos m)]
        congr 1; push_cast; ring
      · simp
      · have hnot_lt : ¬(m < ℓ) := not_lt_of_gt hgt
        have hne : m ≠ ℓ := ne_of_gt hgt
        simp only [hnot_lt, hgt, ↓reduceIte, hne]
        congr 1
        rw [← Real.rpow_natCast (r m) (2 * m.1), ← Real.rpow_add (hpos m)]
        congr 1; push_cast; ring
    rw [lintegral_congr_ae hae]
    unfold iteratedRadMeasure
    rw [lintegral_pi_prod _ g_ℓ hg_meas]
    refine Finset.prod_congr rfl fun m _ => ?_
    dsimp [g_ℓ]
    split_ifs
    · rfl
    · rfl
    · simp [Real.volume_Ioo]
  have hformula : (β ⟨0, by omega⟩ + 2 > 0 ∧ ∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0) →
      ∫⁻ z, ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (β j)) ∂(iteratedHartogsMeasure n κ) =
        ENNReal.ofReal ((2 * Real.pi) ^ n *
          ∑ ℓ : Fin n, κ ℓ *
            ∏ m : Fin n,
              if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
              else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1)
              else 1) := by
    rintro ⟨hβ0, hBm⟩
    have hBm_plus2 : ∀ m : Fin n, B m + 2 * (m.1 : ℝ) + 2 > 0 := by
      intro m
      by_cases hm0 : m.1 = 0
      · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hmeq]
        have hB0 : B ⟨0, by omega⟩ = β ⟨0, by omega⟩ := by
          dsimp [B]
          have hsing : Finset.univ.filter (fun j : Fin n => j ≤ (⟨0, by omega⟩ : Fin n)) =
              {⟨0, by omega⟩} := by
            ext j; simp [Fin.le_def, Fin.ext_iff]
          rw [hsing, Finset.sum_singleton]
        rw [hB0]; norm_num; linarith
      · have hm1 : 1 ≤ m.1 := by omega
        linarith [hBm m hm1]
    rw [hbase]
    have hsum_eval : (∑ ℓ : Fin n, ENNReal.ofReal (κ ℓ) *
        ∫⁻ r, ENNReal.ofReal
            (∏ m : Fin n,
              if m < ℓ then (r m) ^ (2 * m.1 + 1)
              else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
          φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n)) =
        ENNReal.ofReal (∑ ℓ : Fin n, κ ℓ *
          ∏ m : Fin n,
            if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
            else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1)
            else 1) := by
      have hterm_nn : ∀ (ℓ m : Fin n), 0 ≤
          (if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
           else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1) else 1) := by
        intro ℓ m
        split_ifs with h1 h2
        · exact (one_div_pos.mpr (hBm_plus2 m)).le
        · have hm1 : 1 ≤ m.1 := by
            have : ℓ.1 < m.1 := h2; omega
          exact (one_div_pos.mpr (hBm m hm1)).le
        · exact zero_le_one
      rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ =>
        mul_nonneg (hκ ℓ).le (Finset.prod_nonneg fun m _ => hterm_nn ℓ m)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hface_prod ℓ, ENNReal.ofReal_mul (hκ ℓ).le]
      congr 1
      have hofReal_p : ∀ s : Finset (Fin n),
          (∏ m ∈ s,
            (if m < ℓ then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ) + 1))
             else if ℓ < m then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ)))
             else 1)) =
          ENNReal.ofReal (∏ m ∈ s,
            if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
            else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1)
            else 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m₀ s hm₀ ih =>
            rw [Finset.prod_insert hm₀, ih, Finset.prod_insert hm₀,
              ENNReal.ofReal_mul (hterm_nn ℓ m₀)]
            congr 1
            split_ifs with h1 h2
            · rw [(lintegral_Ioo_zero_one_rpow (α := B m₀ + 2 * (m₀.1 : ℝ) + 1)).1
                (by linarith [hBm_plus2 m₀])]
              congr 2; ring
            · have hm1 : 1 ≤ m₀.1 := by have : ℓ.1 < m₀.1 := h2; omega
              rw [(lintegral_Ioo_zero_one_rpow (α := B m₀ + 2 * (m₀.1 : ℝ))).1
                (by linarith [hBm m₀ hm1])]
            · simp
      exact hofReal_p Finset.univ
    rw [hsum_eval, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨?_, hformula⟩
  constructor
  · intro hlt_top
    by_contra hnot
    have htop_val : ∫⁻ z, φ (fun j => ‖z j‖) ∂(iteratedHartogsMeasure n κ) = ⊤ := by
      rw [hbase]
      have hc2pi : ENNReal.ofReal ((2 * Real.pi) ^ n) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hexists_face_top : ∃ ℓ₀ : Fin n,
          ENNReal.ofReal (κ ℓ₀) *
            (∫⁻ r, ENNReal.ofReal
                (∏ m : Fin n,
                  if m < ℓ₀ then (r m) ^ (2 * m.1 + 1)
                  else if ℓ₀ < m then (r m) ^ (2 * m.1) else 1) *
              φ (iteratedFaceRadius ℓ₀ r) ∂(iteratedRadMeasure n)) = ⊤ := by
        by_cases hβ0 : β ⟨0, by omega⟩ + 2 > 0
        · have hnot_all : ¬(∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0) :=
            fun hall => hnot ⟨hβ0, hall⟩
          push_neg at hnot_all
          rcases hnot_all with ⟨m_bad, hm_bad1, hm_bad_le⟩
          let ℓ₀ : Fin n := ⟨0, by omega⟩
          refine ⟨ℓ₀, ?_⟩
          rw [hface_prod ℓ₀]
          have hlt_m : ℓ₀ < m_bad := by rw [Fin.lt_def]; dsimp [ℓ₀]; omega
          have hnot_lt_m : ¬(m_bad < ℓ₀) := not_lt_of_gt hlt_m
          have hprod_top : (∏ m : Fin n,
              (if m < ℓ₀ then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ) + 1))
               else if ℓ₀ < m then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ)))
               else 1)) = ⊤ := by
            refine finset_prod_eq_top_of_mem_top (fun m _ => ?_) (Finset.mem_univ m_bad) ?_
            · split_ifs
              · exact lintegral_Ioo_zero_one_rpow_pos _
              · exact lintegral_Ioo_zero_one_rpow_pos _
              · exact zero_lt_one
            · simp only [hnot_lt_m, hlt_m, ↓reduceIte]
              exact (lintegral_Ioo_zero_one_rpow (α := B m_bad + 2 * (m_bad.1 : ℝ))).2
                (by linarith)
          rw [hprod_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hκ ℓ₀)).ne']
        · -- `β 0 + 2 ≤ 0`: test on face `ℓ₀ = ⟨1, by omega⟩` (`since n ≥ 2`)!
          let ℓ₀ : Fin n := ⟨1, by omega⟩
          let m₀ : Fin n := ⟨0, by omega⟩
          refine ⟨ℓ₀, ?_⟩
          rw [hface_prod ℓ₀]
          have hm0_lt : m₀ < ℓ₀ := by rw [Fin.lt_def]; dsimp [m₀, ℓ₀]; omega
          have hB0 : B m₀ = β m₀ := by
            dsimp [B, m₀]
            have hsing : Finset.univ.filter (fun j : Fin n => j ≤ (⟨0, by omega⟩ : Fin n)) =
                {⟨0, by omega⟩} := by
              ext j; simp [Fin.le_def, Fin.ext_iff]
            rw [hsing, Finset.sum_singleton]
          have hprod_top : (∏ m : Fin n,
              (if m < ℓ₀ then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ) + 1))
               else if ℓ₀ < m then ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (B m + 2 * (m.1 : ℝ)))
               else 1)) = ⊤ := by
            refine finset_prod_eq_top_of_mem_top (fun m _ => ?_) (Finset.mem_univ m₀) ?_
            · split_ifs
              · exact lintegral_Ioo_zero_one_rpow_pos _
              · exact lintegral_Ioo_zero_one_rpow_pos _
              · exact zero_lt_one
            · simp only [hm0_lt, ↓reduceIte]
              rw [hB0]
              dsimp [m₀]
              exact (lintegral_Ioo_zero_one_rpow (α := β ⟨0, by omega⟩ + 2 * (0 : ℝ) + 1)).2
                (by linarith)
          rw [hprod_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hκ ℓ₀)).ne']
      rcases hexists_face_top with ⟨ℓ₀, hℓ₀_top⟩
      have hsum_top : (∑ ℓ : Fin n, ENNReal.ofReal (κ ℓ) *
          ∫⁻ r, ENNReal.ofReal
              (∏ m : Fin n,
                if m < ℓ then (r m) ^ (2 * m.1 + 1)
                else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
            φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n)) = ⊤ := by
        rw [← top_le_iff, ← hℓ₀_top]
        exact finset_single_le_sum_ennreal Finset.univ
          (fun ℓ : Fin n => ENNReal.ofReal (κ ℓ) *
            ∫⁻ r, ENNReal.ofReal
                (∏ m : Fin n,
                  if m < ℓ then (r m) ^ (2 * m.1 + 1)
                  else if ℓ < m then (r m) ^ (2 * m.1) else 1) *
              φ (iteratedFaceRadius ℓ r) ∂(iteratedRadMeasure n))
          (Finset.mem_univ ℓ₀)
      rw [hsum_top, ENNReal.mul_top hc2pi]
    exact lt_irrefl ⊤ (htop_val ▸ hlt_top)
  · intro hcond
    rw [hformula hcond]
    exact ENNReal.ofReal_lt_top

/-- Laurent monomial `z^α = ∏_{j : Fin n} z_j^{α_j}` on `ℂ^n`. -/
def iteratedMonomial {n : ℕ} (α : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (z j) ^ (α j)

theorem measurable_iteratedMonomial {n : ℕ} (α : Fin n → ℤ) :
    Measurable (iteratedMonomial α) := by
  have h : ∀ s : Finset (Fin n),
      Measurable (fun z : Fin n → ℂ => ∏ j ∈ s, (z j) ^ (α j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact measurable_const
    | @insert j s hj ih =>
        have hj_m : Measurable (fun z : Fin n → ℂ => (z j) ^ (α j)) := by
          cases hα : α j with
          | ofNat k =>
              have heq : (fun z : Fin n → ℂ => (z j) ^ Int.ofNat k) = fun z => (z j) ^ k :=
                funext fun z => zpow_natCast (z j) k
              rw [heq]
              exact ((continuous_apply j).pow k).measurable
          | negSucc k =>
              have heq : (fun z : Fin n → ℂ => (z j) ^ Int.negSucc k) =
                  fun z => ((z j) ^ (k + 1))⁻¹ := funext fun z => zpow_negSucc (z j) k
              rw [heq]
              exact (((continuous_apply j).pow (k + 1)).measurable).inv
        have hpt : (fun z : Fin n → ℂ => ∏ j' ∈ insert j s, (z j') ^ (α j')) =
            (fun z => (z j) ^ (α j)) * (fun z => ∏ j' ∈ s, (z j') ^ (α j')) := by
          ext z; simp [Finset.prod_insert hj]
        rw [hpt]; exact hj_m.mul ih
  exact h Finset.univ

/-- Critical singular Laurent exponent `α_min = (0, -1, ..., -1)` and monomial
`ψ_min^{(n)}(z) = (z_1 ··· z_{n-1})⁻¹` (`0`-indexed) on `bℍ_n`. -/
def alphaMinIterated (n : ℕ) : Fin n → ℤ :=
  fun j => if j.1 = 0 then 0 else -1

def psiMinIterated (n : ℕ) : (Fin n → ℂ) → ℂ :=
  iteratedMonomial (alphaMinIterated n)

private theorem norm_iteratedMonomial_rpow_ae {n : ℕ} (α : Fin n → ℤ) {q : ℝ} (hq : 0 < q)
    {κ : Fin n → ℝ} :
    ∀ᵐ z ∂(iteratedHartogsMeasure n κ),
      ‖iteratedMonomial α z‖ₑ ^ q =
        ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (q * (α j : ℝ))) := by
  have hall_pos : ∀ᵐ z ∂(iteratedHartogsMeasure n κ), ∀ j : Fin n, 0 < ‖z j‖ := by
    unfold iteratedHartogsMeasure
    have hfin_ae : ∀ ℓ : Fin n, ∀ᵐ z ∂(iteratedFaceMeasure n κ ℓ), ∀ j : Fin n, 0 < ‖z j‖ := by
      intro ℓ
      unfold iteratedFaceMeasure iteratedBaseMeasure
      rw [ae_map_iff (continuous_iteratedParamFace n ℓ).measurable.aemeasurable
        (measurableSet_forall_fin (α := Fin n → ℂ) fun j => measurableSet_lt measurable_const
          (measurable_pi_apply j).norm)]
      filter_upwards [Filter.Eventually.filter_mono
        (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_iteratedRadMeasure_mem_Ioo n))] with x hx j
      exact ((iteratedParamFace_geometry ℓ hx (θ := x.2)).1 j).2.1
    exact ae_finset_sum_of_forall Finset.univ _ fun ℓ _ => hfin_ae ℓ
  filter_upwards [hall_pos] with z hz
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  congr 1
  unfold iteratedMonomial
  rw [norm_prod]
  have hprod_pow : ∀ s : Finset (Fin n),
      (∏ j ∈ s, ‖(z j) ^ (α j)‖) ^ q = ∏ j ∈ s, ‖z j‖ ^ (q * (α j : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | @insert j₀ s hj₀ ih =>
        rw [Finset.prod_insert hj₀,
          Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun j _ => norm_nonneg _),
          ih, Finset.prod_insert hj₀]
        congr 1
        rw [norm_zpow, ← Real.rpow_intCast ‖z j₀‖ (α j₀), ← Real.rpow_mul (hz j₀).le,
          mul_comm (α j₀ : ℝ) q]
  exact hprod_pow Finset.univ

/-- **Theorem 3.1(1) — Complete Orthogonal Laurent Lattice `ℒ_n` (`eqs. (3.4)–(3.5)`) & Naive-Mode
Divergence:**
For every `n ≥ 2` and positive face weights `κ : Fin n → ℝ`:
1. `z^α ∈ L²(bℍ_n, σ_{n, κ}) ↔ (0 ≤ α_0 ∧ ∀ m ≥ 1, -(m : ℤ) ≤ ∑_{j ≤ m} α_j)`.
2. Distinct modes `α₁ ≠ α₂` in `ℒ_n` are strictly orthogonal in `L²(bℍ_n, σ_{n, κ})`.
3. `ψ_min^{(n)}(z) = (z_1 ··· z_{n-1})⁻¹` has `0 < ∫⁻ ‖ψ_min^{(n)}‖² ∂σ_{n, κ} < ⊤`, while
   `∫⁻ ‖ψ_min^{(n)}‖^q ∂σ_{n, κ} = ⊤` for all `q ≥ p_+(n)` (hence throughout `[p_+(n), 2n - 1]` for `n ≥ 3`). -/
theorem iteratedHartogs_laurent_lattice_and_orthogonality {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ) :
    (∀ α : Fin n → ℤ,
      ∫⁻ z, ‖iteratedMonomial α z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) < ⊤ ↔
        (0 ≤ α ⟨0, by omega⟩ ∧
          ∀ m : Fin n, 1 ≤ m.1 →
            -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α j)) ∧
    (∀ {α₁ α₂ : Fin n → ℤ},
      (0 ≤ α₁ ⟨0, by omega⟩ ∧
        ∀ m : Fin n, 1 ≤ m.1 →
          -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α₁ j) →
      (0 ≤ α₂ ⟨0, by omega⟩ ∧
        ∀ m : Fin n, 1 ≤ m.1 →
          -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α₂ j) →
      α₁ ≠ α₂ →
      ∫ z, iteratedMonomial α₁ z * star (iteratedMonomial α₂ z)
        ∂(iteratedHartogsMeasure n κ) = 0) ∧
    (0 < ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) ∧
      ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) < ⊤ ∧
      (∀ {q : ℝ}, iteratedPPlus n ≤ q →
        ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ q ∂(iteratedHartogsMeasure n κ) = ⊤)) := by
  have hlattice_iff : ∀ α : Fin n → ℤ,
      ∫⁻ z, ‖iteratedMonomial α z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) < ⊤ ↔
        (0 ≤ α ⟨0, by omega⟩ ∧
          ∀ m : Fin n, 1 ≤ m.1 →
            -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α j) := by
    intro α
    rw [lintegral_congr_ae (norm_iteratedMonomial_rpow_ae α (by norm_num : (0 : ℝ) < 2)),
      (iteratedHartogs_moment_iff_and_formula hn hκ (fun j => 2 * (α j : ℝ))).1]
    constructor
    · rintro ⟨h0, hm⟩
      refine ⟨?_, fun m hm1 => ?_⟩
      · have hgt_int : (-1 : ℤ) < α ⟨0, by omega⟩ := by
          by_contra hc; push_neg at hc
          have hr : (α ⟨0, by omega⟩ : ℝ) ≤ -1 := by exact_mod_cast hc
          linarith
        omega
      · set S : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α j
        have hS_real : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), 2 * (α j : ℝ)) =
            2 * (S : ℝ) := by
          dsimp [S]; rw [← Finset.mul_sum]; push_cast; rfl
        have hgt := hm m hm1
        dsimp only at hgt
        rw [hS_real] at hgt
        by_contra hc; push_neg at hc
        have hle_int : S ≤ -(m.1 : ℤ) - 1 := by omega
        have hle_real : (S : ℝ) ≤ -(m.1 : ℝ) - 1 := by exact_mod_cast hle_int
        linarith
    · rintro ⟨h0, hm⟩
      refine ⟨?_, fun m hm1 => ?_⟩
      · have hr : (0 : ℝ) ≤ (α ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h0
        linarith
      · set S : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α j
        have hS_real : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), 2 * (α j : ℝ)) =
            2 * (S : ℝ) := by
          dsimp [S]; rw [← Finset.mul_sum]; push_cast; rfl
        dsimp only
        rw [hS_real]
        have hge_real : -(m.1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hm m hm1
        linarith
  refine ⟨hlattice_iff, ?_, ?_⟩
  · -- Pairwise angular orthogonality in `L²(bℍ_n, σ_{n, κ})`
    intro α₁ α₂ hα₁ hα₂ hne
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin n, α₁ j₀ ≠ α₂ j₀ := Function.ne_iff.mp hne
    have hdiff_ne : α₁ j₀ - α₂ j₀ ≠ 0 := sub_ne_zero.mpr hj₀_ne
    let F : (Fin n → ℂ) → ℂ := fun z => iteratedMonomial α₁ z * star (iteratedMonomial α₂ z)
    have hF_meas : Measurable F :=
      (measurable_iteratedMonomial α₁).mul
        ((continuous_star (R := ℂ)).measurable.comp (measurable_iteratedMonomial α₂))
    have hF_int : Integrable F (iteratedHartogsMeasure n κ) := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
      calc
        ∫⁻ z, ‖F z‖ₑ ∂(iteratedHartogsMeasure n κ)
            = ∫⁻ z, ‖iteratedMonomial α₁ z‖ₑ * ‖iteratedMonomial α₂ z‖ₑ
                ∂(iteratedHartogsMeasure n κ) :=
              lintegral_congr fun z => enorm_mul_star_eq' _ _
        _ ≤ (∫⁻ z, ‖iteratedMonomial α₁ z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ)) ^ (1 / (2 : ℝ)) *
              (∫⁻ z, ‖iteratedMonomial α₂ z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq2
              (measurable_iteratedMonomial α₁).eNorm.aemeasurable
              (measurable_iteratedMonomial α₂).eNorm.aemeasurable
        _ < ⊤ := by
            have hf1 := (hlattice_iff α₁).mpr hα₁
            have hf2 := (hlattice_iff α₂).mpr hα₂
            exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf1.ne)
              (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne)
    unfold iteratedHartogsMeasure at hF_int ⊢
    rw [integral_finsetSum_measure fun ℓ _ =>
      hF_int.mono_measure (measure_le_finset_sum Finset.univ (iteratedFaceMeasure n κ) (Finset.mem_univ ℓ))]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    unfold iteratedFaceMeasure iteratedBaseMeasure
    rw [integral_map (continuous_iteratedParamFace n ℓ).measurable.aemeasurable
        hF_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
            ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1) from
          ((measurable_iteratedFaceWeight κ ℓ).comp measurable_fst).ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    let rad_fn : (Fin n → ℝ) → ℂ := fun r =>
      ((iteratedFaceWeight κ ℓ r *
        ∏ j : Fin n, (iteratedFaceRadius ℓ r j) ^ ((α₁ j : ℝ) + (α₂ j : ℝ)) : ℝ) : ℂ)
    let ang_fn : Fin n → ℝ → ℂ := fun j θ =>
      Complex.exp (((α₁ j - α₂ j : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hstar_exp : ∀ (q : ℤ) (θ : ℝ),
        (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I) ^ q) =
          Complex.exp ((-(q : ℂ)) * (θ : ℂ) * Complex.I) := by
      intro q θ
      rw [← Complex.exp_int_mul, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal]; ring
    have hae_pt : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)),
        (ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1)).toReal • F (iteratedParamFace n ℓ x) =
          rad_fn x.1 * ∏ j : Fin n, ang_fn j (x.2 j) := by
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_iteratedRadMeasure_mem_Ioo n)] with x hx
      have hw_nn : 0 ≤ iteratedFaceWeight κ ℓ x.1 := by
        unfold iteratedFaceWeight
        refine mul_nonneg (hκ ℓ).le (Finset.prod_nonneg fun m _ => ?_)
        split_ifs
        · exact pow_nonneg (hx m).1.le _
        · exact pow_nonneg (hx m).1.le _
        · exact zero_le_one
      rw [ENNReal.toReal_ofReal hw_nn, Complex.real_smul]
      have hcoord : ∀ j : Fin n,
          (iteratedParamFace n ℓ x j) ^ (α₁ j) *
            (starRingEnd ℂ) ((iteratedParamFace n ℓ x j) ^ (α₂ j)) =
          (((iteratedFaceRadius ℓ x.1 j) ^ ((α₁ j : ℝ) + (α₂ j : ℝ)) : ℝ) : ℂ) *
            ang_fn j (x.2 j) := by
        intro j
        have hRj : 0 < iteratedFaceRadius ℓ x.1 j :=
          ((iteratedParamFace_geometry ℓ hx (θ := x.2)).1 j).2.1 |> fun h => by
            rwa [((iteratedParamFace_geometry ℓ hx (θ := x.2)).1 j).1] at h
        dsimp [iteratedParamFace, ang_fn]
        rw [mul_zpow, mul_zpow, map_mul, map_zpow₀, Complex.conj_ofReal,
          hstar_exp (α₂ j) (x.2 j), ← Complex.exp_int_mul]
        have hr1 : ((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₁ j)) *
            ((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₂ j)) =
            (((iteratedFaceRadius ℓ x.1 j) ^ ((α₁ j : ℝ) + (α₂ j : ℝ)) : ℝ) : ℂ) := by
          norm_cast
          exact (zpow_add₀ hRj.ne' (α₁ j) (α₂ j)).symm
        have he1 : Complex.exp ((α₁ j : ℂ) * ((x.2 j : ℂ) * Complex.I)) *
            Complex.exp ((-(α₂ j : ℂ)) * (x.2 j : ℂ) * Complex.I) =
            Complex.exp (((α₁ j - α₂ j : ℤ) : ℂ) * (x.2 j : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
        calc
          ((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₁ j) *
              Complex.exp ((α₁ j : ℂ) * ((x.2 j : ℂ) * Complex.I))) *
            ((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₂ j) *
              Complex.exp ((-(α₂ j : ℂ)) * (x.2 j : ℂ) * Complex.I))
              = (((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₁ j)) *
                  ((iteratedFaceRadius ℓ x.1 j : ℂ) ^ (α₂ j))) *
                (Complex.exp ((α₁ j : ℂ) * ((x.2 j : ℂ) * Complex.I)) *
                  Complex.exp ((-(α₂ j : ℂ)) * (x.2 j : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hr1, he1]
      have hprod_eq : (∏ j : Fin n, (iteratedParamFace n ℓ x j) ^ (α₁ j)) *
          (∏ j : Fin n, (starRingEnd ℂ) ((iteratedParamFace n ℓ x j) ^ (α₂ j))) =
          (∏ j : Fin n, (((iteratedFaceRadius ℓ x.1 j) ^ ((α₁ j : ℝ) + (α₂ j : ℝ)) : ℝ) : ℂ)) *
          (∏ j : Fin n, ang_fn j (x.2 j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => hcoord j
      dsimp [F, iteratedMonomial, rad_fn]
      simp only [map_prod]
      rw [hprod_eq]
      push_cast; ring
    let ang_prod : (Fin n → ℝ) → ℂ := fun y => ∏ j : Fin n, ang_fn j (y j)
    rw [integral_congr_ae hae_pt]
    change ∫ a, rad_fn a.1 * ang_prod a.2 ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) = 0
    rw [MeasureTheory.integral_prod_mul rad_fn ang_prod]
    dsimp only [ang_prod]
    unfold iteratedAngMeasure
    rw [integral_pi_prod _ ang_fn]
    have hj₀_zero : ∫ θ in Ioo (-Real.pi) Real.pi, ang_fn j₀ θ = 0 :=
      integral_exp_int_mul_I_Ioo_neg_pi_pi hdiff_ne
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀_zero, mul_zero]
  · -- `ψ_min^{(n)}` `L²` positivity/finiteness and `L^q` divergence for `q ≥ p_+(n)`
    have hsum_alpha : ∀ m : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), alphaMinIterated n j) = -(m.1 : ℤ) := by
      intro m
      unfold alphaMinIterated
      have hpart : Finset.univ.filter (fun j : Fin n => j ≤ m) =
          insert ⟨0, by omega⟩ (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]
        omega
      have hnot : (⟨0, by omega⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m) := by simp
      rw [hpart, Finset.sum_insert hnot]
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m),
          (if j.1 = 0 then (0 : ℤ) else -1) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m), (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne0 : j.1 ≠ 0 := by omega
        simp [hne0]
      rw [hcongr, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m)).card = m.1 := by
        let f_bij : Fin m.1 → Fin n := fun i => ⟨i.1 + 1, by have := i.2; have := m.2; omega⟩
        have hbij : Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m) =
            Finset.univ.map ⟨f_bij, fun a b hab => Fin.ext (by
              have := congrArg Fin.val hab; dsimp [f_bij] at this; omega)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.le_def]
          constructor
          · rintro ⟨hj1, hjm⟩
            refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            ext
            change (f_bij ⟨j.1 - 1, _⟩).1 = j.1
            dsimp only [f_bij]
            omega
          · rintro ⟨i, rfl⟩
            change 1 ≤ (f_bij i).1 ∧ (f_bij i).1 ≤ m.1
            dsimp only [f_bij]
            have := i.2
            omega
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard]; simp
    have hpsi_mem : 0 ≤ alphaMinIterated n ⟨0, by omega⟩ ∧
        ∀ m : Fin n, 1 ≤ m.1 →
          -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), alphaMinIterated n j := by
      refine ⟨by unfold alphaMinIterated; simp, fun m _ => by rw [hsum_alpha m]⟩
    have hfin2 : ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) < ⊤ :=
      (hlattice_iff (alphaMinIterated n)).mpr hpsi_mem
    have hpos2 : 0 < ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ) := by
      unfold psiMinIterated
      rw [lintegral_congr_ae (norm_iteratedMonomial_rpow_ae (alphaMinIterated n)
        (by norm_num : (0 : ℝ) < 2))]
      have hcond2 : 2 * (alphaMinIterated n ⟨0, by omega⟩ : ℝ) + 2 > 0 ∧
          ∀ m : Fin n, 1 ≤ m.1 →
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m),
              2 * (alphaMinIterated n j : ℝ)) + 2 * (m.1 : ℝ) + 1 > 0 := by
        refine ⟨by unfold alphaMinIterated; simp, fun m _ => ?_⟩
        rw [← Finset.mul_sum]
        have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m),
            (alphaMinIterated n j : ℝ)) = -(m.1 : ℝ) := by
          exact_mod_cast hsum_alpha m
        rw [hs]; linarith
      rw [(iteratedHartogs_moment_iff_and_formula hn hκ _).2 hcond2]
      refine ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)
      refine Finset.sum_pos (fun ℓ _ => mul_pos (hκ ℓ) (Finset.prod_pos fun m _ => ?_))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      split_ifs with h1 h2
      · by_cases hm0 : m.1 = 0
        · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
          rw [hmeq]
          have h0_s : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ (⟨0, by omega⟩ : Fin n)),
              2 * (alphaMinIterated n j : ℝ)) = 0 := by
            rw [← Finset.mul_sum]
            have hs0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ (⟨0, by omega⟩ : Fin n)),
                (alphaMinIterated n j : ℝ)) = 0 := by
              have := hsum_alpha ⟨0, by omega⟩; exact_mod_cast this
            rw [hs0, mul_zero]
          dsimp only
          rw [h0_s]; norm_num
        · exact one_div_pos.mpr (by linarith [hcond2.2 m (by omega)])
      · have hm1 : 1 ≤ m.1 := by have : ℓ.1 < m.1 := h2; omega
        exact one_div_pos.mpr (hcond2.2 m hm1)
      · exact zero_lt_one
    refine ⟨hpos2, hfin2, fun {q} hq_ge => ?_⟩
    have hpp_gt2 := ((iteratedHartogs_exponents_and_naive_refutation.1 hn).1).2.2
    have hq_pos : 0 < q := by linarith
    unfold psiMinIterated
    rw [lintegral_congr_ae (norm_iteratedMonomial_rpow_ae (alphaMinIterated n) hq_pos)]
    by_contra hne_top
    have hlt := lt_top_iff_ne_top.mpr hne_top
    rw [(iteratedHartogs_moment_iff_and_formula hn hκ
      (fun j => q * (alphaMinIterated n j : ℝ))).1] at hlt
    let m_top : Fin n := ⟨n - 1, by omega⟩
    have htop := hlt.2 m_top (by dsimp [m_top]; omega)
    dsimp only at htop
    rw [← Finset.mul_sum] at htop
    have hs_top : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m_top),
        (alphaMinIterated n j : ℝ)) = -((n : ℝ) - 1) := by
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m_top),
          (alphaMinIterated n j : ℝ)) = -(m_top.1 : ℝ) := by exact_mod_cast hsum_alpha m_top
      rw [h1]; dsimp [m_top]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm_val : (m_top.1 : ℝ) = (n : ℝ) - 1 := by
      dsimp [m_top]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hs_top, hm_val] at htop
    unfold iteratedPPlus at hq_ge
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ hnm1_pos] at hq_ge
    nlinarith

/-! ## 5. Rank-1 Critical Mode `φ_min^{(n)}`, Two-Sided Blow-Up, & Critical Orlicz Witness -/

/-- Normalized `L²(bℍ_n, σ_{n, κ})` critical singular basis element `φ_min^{(n), κ}`. -/
def phiMinIterated (n : ℕ) (κ : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  (((∫⁻ w, ‖psiMinIterated n w‖ₑ ^ (2 : ℝ) ∂(iteratedHartogsMeasure n κ)).toReal ^
    (-1 / 2 : ℝ) : ℝ) : ℂ) * psiMinIterated n z

/-- Rank-1 orthogonal projection `P_min^{(n), κ} f = ⟨f, φ_min^{(n), κ}⟩ φ_min^{(n), κ}` on `bℍ_n`. -/
def iteratedRankOnePMin (n : ℕ) (κ : Fin n → ℝ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∫ w, f w * star (phiMinIterated n κ w) ∂(iteratedHartogsMeasure n κ)) * phiMinIterated n κ z

/-- Smooth bounded top-face witness `f_top^{(n)}` supported on `{|z_{n-1}| = 1, (1/2)^n ≤ |z_j| ≤ 1}`. -/
def iteratedTopWitness (n : ℕ) (z : Fin n → ℂ) : ℂ :=
  if 1 ≤ n ∧ (∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1) ∧
      (∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1) then
    psiMinIterated n z
  else 0

/-- Radial critical Orlicz counterexample witness on face `F_1` (`‖z_0‖ = ‖z_1‖`) of `bℍ_n`. -/
def iteratedOrliczWitness (n : ℕ) (V : ℝ) (z : Fin n → ℂ) : ℂ :=
  if h2 : 2 ≤ n then
    let J : ℝ := 2 * (n : ℝ) - 1
    let D : ℝ := (n : ℝ) - 1
    let α : ℝ := ((J - D) / J + 1) / 2
    let r : ℝ := ‖z ⟨n - 1, by omega⟩‖
    let u : ℝ := Real.log (1 / r)
    let v : ℝ := Real.log (1 + u)
    if ‖z ⟨0, by omega⟩‖ = ‖z ⟨1, by omega⟩‖ ∧ 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V ∧
        psiMinIterated n z ≠ 0 then
      (psiMinIterated n z / (‖psiMinIterated n z‖ : ℂ)) *
        ((r ^ (-(J - D)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-α) : ℝ) : ℂ)
    else 0
  else 0

private theorem iteratedRankOnePMin_blowup_part {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ) :
    let μ := iteratedHartogsMeasure n κ
    (∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ = 1 ∧
      (∀ f g, IsBoundedMeas f → IsBoundedMeas g →
        ∫ z, iteratedRankOnePMin n κ f z * star (g z) ∂μ =
          ∫ z, f z * star (iteratedRankOnePMin n κ g z) ∂μ) ∧
      (∀ f, IsBoundedMeas f →
        ∫⁻ z, ‖iteratedRankOnePMin n κ f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < iteratedPPlus n →
      ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, iteratedPMinus n < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - iteratedPMinus n) ^ (-iteratedBlowupExp n) ≤ M) ∧
    (∀ {p : ℝ}, iteratedPPlus n ≤ p →
      IsBoundedMeas (iteratedTopWitness n) ∧
        eLpNorm (iteratedRankOnePMin n κ (iteratedTopWitness n)) (ENNReal.ofReal p) μ = ⊤) ∧
    (∃ c_norm > (0 : ℝ),
      Measurable (phiMinIterated n κ) ∧
      (∀ z, phiMinIterated n κ z = (c_norm : ℂ) * psiMinIterated n z) ∧
      (∀ f, IsBoundedMeas f → Integrable (fun z => f z * star (phiMinIterated n κ z)) μ) ∧
      (∃ c_phi_lo > (0 : ℝ), ∃ m_sub > (0 : ℝ),
        ENNReal.ofReal m_sub ≤ μ {z : Fin n → ℂ | c_phi_lo ≤ ‖phiMinIterated n κ z‖})) := by
  intro μ
  obtain ⟨⟨hp_m_gt1, hp_m_lt2, hp_p_gt2⟩, hp_m_conj, hinv_pp, ⟨hbeta_m1, hbeta_pp⟩, _, _⟩ :=
    iteratedHartogs_exponents_and_naive_refutation.1 hn
  obtain ⟨_, _, ⟨hpsi_pos, hpsi_fin, hpsi_div⟩⟩ :=
    iteratedHartogs_laurent_lattice_and_orthogonality hn hκ
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpsi_meas : Measurable (psiMinIterated n) := measurable_iteratedMonomial _
  set S₂ : ℝ := (∫⁻ w, ‖psiMinIterated n w‖ₑ ^ (2 : ℝ) ∂μ).toReal
  have hS₂_pos : 0 < S₂ := ENNReal.toReal_pos hpsi_pos.ne' hpsi_fin.ne
  set c_norm : ℝ := S₂ ^ (-1 / 2 : ℝ)
  have hc_pos : 0 < c_norm := Real.rpow_pos_of_pos hS₂_pos _
  have hc_sq : c_norm ^ (2 : ℝ) * S₂ = 1 := by
    dsimp [c_norm]
    rw [← Real.rpow_mul hS₂_pos.le, show (-1 / 2 : ℝ) * 2 = -1 by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hS₂_pos.ne']
  have hphi_meas : Measurable (phiMinIterated n κ) := measurable_const.mul hpsi_meas
  have hphi_norm : ∀ z, ‖phiMinIterated n κ z‖ = c_norm * ‖psiMinIterated n z‖ := fun z => by
    unfold phiMinIterated
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hphi_L2 : ∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    have hc : ∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (c_norm ^ (2 : ℝ)) * ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← lintegral_const_mul _ (hpsi_meas.eNorm.pow_const (2 : ℝ))]
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, hphi_norm z, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg _)) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.mul_rpow hc_pos.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
    rw [hc, ← ENNReal.ofReal_toReal hpsi_fin.ne, ← ENNReal.ofReal_mul (by positivity),
      hc_sq, ENNReal.ofReal_one]
  have hphi_L1 : Integrable (phiMinIterated n κ) μ := by
    refine ⟨hphi_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ z, ‖phiMinIterated n κ z‖ₑ ∂μ = ∫⁻ z, ‖phiMinIterated n κ z‖ₑ * 1 ∂μ := by simp
      _ ≤ (∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ _z, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hphi_meas.eNorm.aemeasurable aemeasurable_const
      _ = 1 * (μ Set.univ) ^ (1 / (2 : ℝ)) := by rw [hphi_L2, ENNReal.one_rpow]; simp
      _ < ⊤ := by
          rw [one_mul]
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top μ Set.univ).ne
  have hbm_int_pair : ∀ f, IsBoundedMeas f →
      Integrable (fun z => f z * star (phiMinIterated n κ z)) μ := by
    intro f ⟨hfm, B_f, hBf0, hBf⟩
    refine (hphi_L1.norm.const_mul B_f).mono'
      (hfm.mul ((continuous_star (R := ℂ)).measurable.comp hphi_meas)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hBf z) (norm_nonneg _)
  have hP_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ z, iteratedRankOnePMin n κ f z * star (g z) ∂μ =
        ∫ z, f z * star (iteratedRankOnePMin n κ g z) ∂μ := by
    intro f g _ _
    set cf : ℂ := ∫ w, f w * star (phiMinIterated n κ w) ∂μ
    set cg : ℂ := ∫ w, g w * star (phiMinIterated n κ w) ∂μ
    have hlhs : ∫ z, iteratedRankOnePMin n κ f z * star (g z) ∂μ = cf * star cg := by
      have h1 : (fun z => iteratedRankOnePMin n κ f z * star (g z)) =
          fun z => cf * star (g z * star (phiMinIterated n κ z)) := by
        ext z
        dsimp only [iteratedRankOnePMin, cf, μ]
        rw [star_mul, star_star, mul_assoc]
      rw [h1, MeasureTheory.integral_const_mul]
      congr 1
      simpa only [starL'_apply] using
        (starL' ℝ (A := ℂ)).integral_comp_comm (fun w => g w * star (phiMinIterated n κ w))
    have hrhs : ∫ z, f z * star (iteratedRankOnePMin n κ g z) ∂μ = cf * star cg := by
      have h1 : (fun z => f z * star (iteratedRankOnePMin n κ g z)) =
          fun z => (star cg) * (f z * star (phiMinIterated n κ z)) := by
        ext z
        dsimp only [iteratedRankOnePMin, cg, μ]
        rw [star_mul]
        ring
      rw [h1, MeasureTheory.integral_const_mul, mul_comm]
    rw [hlhs, hrhs]
  have hP_L2 : ∀ f, IsBoundedMeas f →
      ∫⁻ z, ‖iteratedRankOnePMin n κ f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
    intro f hf
    set cf : ℂ := ∫ w, f w * star (phiMinIterated n κ w) ∂μ
    have hnorm_P : ∫⁻ z, ‖iteratedRankOnePMin n κ f z‖ₑ ^ (2 : ℝ) ∂μ = ‖cf‖ₑ ^ (2 : ℝ) := by
      have hc : ∫⁻ z, ‖iteratedRankOnePMin n κ f z‖ₑ ^ (2 : ℝ) ∂μ =
          (‖cf‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← lintegral_const_mul _ (hphi_meas.eNorm.pow_const (2 : ℝ))]
        refine lintegral_congr fun z => ?_
        unfold iteratedRankOnePMin
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      rw [hc, hphi_L2, mul_one]
    rw [hnorm_P]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hcs : ‖cf‖ₑ ≤ (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      calc
        ‖cf‖ₑ ≤ ∫⁻ z, ‖f z * star (phiMinIterated n κ z)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ z, ‖f z‖ₑ * ‖phiMinIterated n κ z‖ₑ ∂μ :=
            lintegral_congr fun z => enorm_mul_star_eq' _ _
        _ ≤ (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
              (∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq2 hf.1.eNorm.aemeasurable
              hphi_meas.eNorm.aemeasurable
        _ = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
            rw [hphi_L2, ENNReal.one_rpow, mul_one]
    calc
      ‖cf‖ₑ ^ (2 : ℝ)
          ≤ ((∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hcs (by norm_num)
      _ = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
            rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
  -- Top-face witness `iteratedTopWitness n` properties:
  let m_top : Fin n := ⟨n - 1, by omega⟩
  have htop_bm : IsBoundedMeas (iteratedTopWitness n) := by
    unfold iteratedTopWitness
    have hS1 : MeasurableSet {z : Fin n → ℂ | 1 ≤ n} := measurableSet_const_prop _
    have hS2 : MeasurableSet {z : Fin n → ℂ | ∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1} := by
      have heq : {z : Fin n → ℂ | ∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1} =
          {z : Fin n → ℂ | ‖z m_top‖ = 1} := by
        ext z; simp only [mem_setOf_eq, m_top]
        exact ⟨fun h => h (by omega), fun h _ => h⟩
      rw [heq]
      exact measurableSet_eq_fun (measurable_pi_apply m_top).norm measurable_const
    have hS3 : MeasurableSet {z : Fin n → ℂ | ∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1} :=
      measurableSet_forall_fin fun j =>
        (measurableSet_le measurable_const (measurable_pi_apply j).norm).inter
          (measurableSet_le (measurable_pi_apply j).norm measurable_const)
    refine ⟨Measurable.ite (hS1.inter (hS2.inter hS3)) hpsi_meas measurable_const,
      ((2 : ℝ) ^ n) ^ n, by positivity, fun z => ?_⟩
    dsimp only; split_ifs with hz
    · unfold psiMinIterated iteratedMonomial alphaMinIterated
      rw [norm_prod]
      have hfac_le : ∀ j : Fin n, ‖(z j) ^ (if j.1 = 0 then (0 : ℤ) else -1)‖ ≤ (2 : ℝ) ^ n := by
        intro j
        split_ifs with hj0
        · simp; exact one_le_pow₀ (by norm_num)
        · rw [zpow_neg_one, norm_inv]
          have hge := (hz.2.2 j).1
          have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
          calc
            ‖z j‖⁻¹ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ := inv_anti₀ hpos hge
            _ = (2 : ℝ) ^ n := by rw [one_div, inv_pow, inv_inv]
      calc
        ∏ j : Fin n, ‖(z j) ^ (if j.1 = 0 then (0 : ℤ) else -1)‖
            ≤ ∏ _j : Fin n, (2 : ℝ) ^ n :=
              finset_prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun j _ => hfac_le j
        _ = ((2 : ℝ) ^ n) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [norm_zero]; positivity
  -- Positive inner product `‖∫ iteratedTopWitness n * star phiMinIterated‖ ≥ c_top_in > 0`
  -- and positive `μ`-measure on `F_n` where `‖phiMinIterated‖ ≥ c_phi_lo > 0`:
  have htop_inner_and_sub :
      (0 < ‖∫ z, iteratedTopWitness n z * star (phiMinIterated n κ z) ∂μ‖) ∧
      (∃ c_phi_lo > (0 : ℝ), ∃ m_sub > (0 : ℝ),
        ENNReal.ofReal m_sub ≤ μ {z : Fin n → ℂ | c_phi_lo ≤ ‖phiMinIterated n κ z‖}) := by
    let gr : (Fin n → ℂ) → ℝ := fun z =>
      if 1 ≤ n ∧ (∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1) ∧
          (∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1) then
        c_norm * ‖psiMinIterated n z‖ ^ 2
      else 0
    have hS_top : MeasurableSet {z : Fin n → ℂ |
        1 ≤ n ∧ (∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1) ∧
          (∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1)} := by
      have hn1 : 1 ≤ n := by omega
      have heq : {z : Fin n → ℂ |
          1 ≤ n ∧ (∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1) ∧
            (∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1)} =
          {z : Fin n → ℂ | ‖z m_top‖ = 1} ∩
            {z : Fin n → ℂ | ∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1} := by
        ext z; simp only [mem_setOf_eq, mem_inter_iff, hn1, true_and, m_top]
        exact ⟨fun h => ⟨h.1 (by omega), h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩
      rw [heq]
      exact (measurableSet_eq_fun (measurable_pi_apply m_top).norm measurable_const).inter
        (measurableSet_forall_fin (α := Fin n → ℂ) fun j =>
          (measurableSet_le measurable_const (measurable_pi_apply j).norm).inter
            (measurableSet_le (measurable_pi_apply j).norm measurable_const))
    have hgr_m : Measurable gr :=
      Measurable.ite hS_top ((hpsi_meas.norm.pow_const 2).const_mul c_norm) measurable_const
    have hgr_nn : ∀ z, 0 ≤ gr z := fun z => by
      dsimp [gr]; split_ifs
      · positivity
      · exact le_rfl
    have hpt_gr : ∀ z, iteratedTopWitness n z * star (phiMinIterated n κ z) = (gr z : ℂ) := by
      intro z
      unfold iteratedTopWitness phiMinIterated
      dsimp [gr]
      split_ifs with hz
      · simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        calc
          psiMinIterated n z * ((c_norm : ℂ) * (starRingEnd ℂ) (psiMinIterated n z))
              = (c_norm : ℂ) * (psiMinIterated n z * (starRingEnd ℂ) (psiMinIterated n z)) := by ring
          _ = (c_norm : ℂ) * ((‖psiMinIterated n z‖ : ℂ) ^ 2) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          _ = ((c_norm * ‖psiMinIterated n z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      · simp
    -- Lower bound on face `m_top` over the parameter sub-box `r ∈ (1/2, 1)^n`!
    let box_half : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Ioo (1 / 2 : ℝ) 1
    have hbox_meas : MeasurableSet box_half :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hrad_box_meas : iteratedRadMeasure n box_half = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      unfold iteratedRadMeasure box_half
      rw [Measure.pi_pi]
      have h1d : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (1 / 2 : ℝ) 1) =
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo,
          max_eq_left (by norm_num), min_eq_left le_rfl, Real.volume_Ioo]
        norm_num
      simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) n).symm
    have hang_meas : iteratedAngMeasure n Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ n) := by
      unfold iteratedAngMeasure
      rw [Measure.pi_univ]
      have h1d : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ =
          ENNReal.ofReal (2 * Real.pi) := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
          sub_neg_eq_add, ← two_mul]
      simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) n).symm
    -- On `x.1 ∈ box_half` for face `m_top`:
    -- `‖z m_top‖ = 1`, `∀ j, (1/2)^n ≤ ‖z j‖ ≤ 1`, `‖psiMinIterated n z‖ ≥ 1`,
    -- and `iteratedFaceWeight κ m_top x.1 ≥ κ m_top * ((1/2)^(2n))^n`!
    have hon_box : ∀ x : (Fin n → ℝ) × (Fin n → ℝ), x.1 ∈ box_half →
        let z := iteratedParamFace n m_top x
        (1 ≤ n ∧ (∀ h : 0 < n, ‖z ⟨n - 1, by omega⟩‖ = 1) ∧
          (∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1)) ∧
        1 ≤ ‖psiMinIterated n z‖ ∧
        κ m_top * ((1 / 2 : ℝ) ^ (2 * n)) ^ n ≤ iteratedFaceWeight κ m_top x.1 := by
      intro x hx_box z
      have hxr : ∀ m : Fin n, x.1 m ∈ Ioo (0 : ℝ) 1 := fun m =>
        ⟨by linarith [(hx_box m (mem_univ m)).1], (hx_box m (mem_univ m)).2⟩
      have hgeom := iteratedParamFace_geometry m_top hxr (θ := x.2)
      have hz_top : ‖z m_top‖ = 1 := hgeom.2.2 (by dsimp [m_top]; omega)
      have hz_bounds : ∀ j : Fin n, (1 / 2 : ℝ) ^ n ≤ ‖z j‖ ∧ ‖z j‖ ≤ 1 := by
        intro j
        refine ⟨?_, (hgeom.1 j).2.2⟩
        rw [(hgeom.1 j).1]
        unfold iteratedFaceRadius
        calc
          (1 / 2 : ℝ) ^ n = ∏ _m : Fin n, (1 / 2 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ m : Fin n,
                (if j ≤ m then (if m = m_top then 1 else x.1 m) else 1) := by
            refine finset_prod_le_prod_real _ (fun _ _ => by norm_num) fun m _ => ?_
            split_ifs
            · norm_num
            · exact (hx_box m (mem_univ m)).1.le
            · norm_num
          _ = _ := by rw [← Finset.prod_filter]
      have hpsi_ge1 : 1 ≤ ‖psiMinIterated n z‖ := by
        unfold psiMinIterated iteratedMonomial alphaMinIterated
        rw [norm_prod]
        refine finset_one_le_prod_real _ fun j _ => ?_
        split_ifs with hj0
        · simp
        · rw [zpow_neg_one, norm_inv]
          exact one_le_inv₀ (hgeom.1 j).2.1 |>.mpr (hgeom.1 j).2.2
      have hw_ge : κ m_top * ((1 / 2 : ℝ) ^ (2 * n)) ^ n ≤ iteratedFaceWeight κ m_top x.1 := by
        unfold iteratedFaceWeight
        refine mul_le_mul_of_nonneg_left ?_ (hκ m_top).le
        calc
          ((1 / 2 : ℝ) ^ (2 * n)) ^ n = ∏ _m : Fin n, (1 / 2 : ℝ) ^ (2 * n) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ m : Fin n,
                (if m < m_top then (x.1 m) ^ (2 * m.1 + 1)
                 else if m_top < m then (x.1 m) ^ (2 * m.1) else 1) := by
            refine finset_prod_le_prod_real _ (fun _ _ => by positivity) fun m _ => ?_
            split_ifs with h1 h2
            · have hexp_le : 2 * m.1 + 1 ≤ 2 * n := by have := m.2; omega
              calc
                (1 / 2 : ℝ) ^ (2 * n) ≤ (1 / 2 : ℝ) ^ (2 * m.1 + 1) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
                _ ≤ (x.1 m) ^ (2 * m.1 + 1) :=
                  pow_le_pow_left₀ (by norm_num) (hx_box m (mem_univ m)).1.le _
            · exfalso; rw [Fin.lt_def] at h2; dsimp [m_top] at h2; have := m.2; omega
            · exact pow_le_one₀ (by norm_num) (by norm_num)
      refine ⟨⟨by omega, fun _ => hz_top, hz_bounds⟩, hpsi_ge1, hw_ge⟩
    set w_min : ℝ := κ m_top * ((1 / 2 : ℝ) ^ (2 * n)) ^ n
    have hw_min_pos : 0 < w_min := mul_pos (hκ m_top) (by positivity)
    set m_sub : ℝ := w_min * ((1 / 2 : ℝ) ^ n * (2 * Real.pi) ^ n)
    have hmsub_pos : 0 < m_sub := by dsimp [m_sub]; positivity
    have hsub_meas : ENNReal.ofReal m_sub ≤
        μ {z : Fin n → ℂ | c_norm ≤ ‖phiMinIterated n κ z‖} := by
      have hS_phi : MeasurableSet {z : Fin n → ℂ | c_norm ≤ ‖phiMinIterated n κ z‖} :=
        measurableSet_le measurable_const hphi_meas.norm
      calc
        ENNReal.ofReal m_sub
            = ENNReal.ofReal w_min *
                ((iteratedRadMeasure n box_half) * (iteratedAngMeasure n Set.univ)) := by
              rw [hrad_box_meas, hang_meas, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul hw_min_pos.le]
        _ = ∫⁻ _x in box_half ×ˢ (Set.univ : Set (Fin n → ℝ)), ENNReal.ofReal w_min
              ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) := by
              simp [Measure.prod_prod, mul_comm]
        _ ≤ ∫⁻ x in iteratedParamFace n m_top ⁻¹' {z | c_norm ≤ ‖phiMinIterated n κ z‖},
              ENNReal.ofReal (iteratedFaceWeight κ m_top x.1)
              ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) := by
              have hsub_set : box_half ×ˢ (Set.univ : Set (Fin n → ℝ)) ⊆
                  iteratedParamFace n m_top ⁻¹' {z | c_norm ≤ ‖phiMinIterated n κ z‖} := by
                intro x hx
                change c_norm ≤ ‖phiMinIterated n κ (iteratedParamFace n m_top x)‖
                rw [hphi_norm]
                have hpsi1 := (hon_box x hx.1).2.1
                nlinarith
              refine (setLIntegral_mono' (hbox_meas.prod MeasurableSet.univ)
                fun x hx => ENNReal.ofReal_le_ofReal (hon_box x hx.1).2.2).trans
                (lintegral_mono_set hsub_set)
        _ = iteratedFaceMeasure n κ m_top {z | c_norm ≤ ‖phiMinIterated n κ z‖} := by
              unfold iteratedFaceMeasure iteratedBaseMeasure
              rw [Measure.map_apply (continuous_iteratedParamFace n m_top).measurable hS_phi,
                withDensity_apply _ ((continuous_iteratedParamFace n m_top).measurable hS_phi)]
        _ ≤ μ {z | c_norm ≤ ‖phiMinIterated n κ z‖} := by
              dsimp [μ, iteratedHartogsMeasure]
              rw [measure_finset_sum_apply]
              exact finset_single_le_sum_ennreal Finset.univ
                (fun ℓ : Fin n => iteratedFaceMeasure n κ ℓ {z | c_norm ≤ ‖phiMinIterated n κ z‖})
                (Finset.mem_univ m_top)
    have hl_gr_pos : 0 < ∫⁻ z, ENNReal.ofReal (gr z) ∂μ := by
      have hle_ind : ENNReal.ofReal (c_norm * m_sub) ≤ ∫⁻ z, ENNReal.ofReal (gr z) ∂μ := by
        calc
          ENNReal.ofReal (c_norm * m_sub)
              = ENNReal.ofReal (w_min * c_norm) *
                  ((iteratedRadMeasure n box_half) * (iteratedAngMeasure n Set.univ)) := by
                dsimp [m_sub]
                rw [hrad_box_meas, hang_meas, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (mul_nonneg hw_min_pos.le hc_pos.le)]
                congr 1; ring
          _ = ∫⁻ _x in box_half ×ˢ (Set.univ : Set (Fin n → ℝ)),
                ENNReal.ofReal (w_min * c_norm)
                ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) := by
                simp [Measure.prod_prod, mul_comm]
          _ ≤ ∫⁻ x, ENNReal.ofReal (iteratedFaceWeight κ m_top x.1) *
                ENNReal.ofReal (gr (iteratedParamFace n m_top x))
                ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)) := by
                rw [← lintegral_indicator (hbox_meas.prod MeasurableSet.univ)]
                refine lintegral_mono fun x => ?_
                by_cases hx : x ∈ box_half ×ˢ (Set.univ : Set (Fin n → ℝ))
                · rw [indicator_of_mem hx]
                  obtain ⟨hcond_x, hpsi_x, hw_x⟩ := hon_box x hx.1
                  dsimp [gr]; rw [if_pos hcond_x, ← ENNReal.ofReal_mul (hw_min_pos.le.trans hw_x)]
                  apply ENNReal.ofReal_le_ofReal
                  have hsq1 : 1 ≤ ‖psiMinIterated n (iteratedParamFace n m_top x)‖ ^ 2 := by
                    nlinarith
                  calc
                    w_min * c_norm ≤ iteratedFaceWeight κ m_top x.1 * c_norm :=
                      mul_le_mul_of_nonneg_right hw_x hc_pos.le
                    _ ≤ iteratedFaceWeight κ m_top x.1 *
                          (c_norm * ‖psiMinIterated n (iteratedParamFace n m_top x)‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hc_pos.le hsq1)
                        (hw_min_pos.le.trans hw_x)
                · rw [indicator_of_notMem hx]; exact zero_le
          _ = ∫⁻ z, ENNReal.ofReal (gr z) ∂(iteratedFaceMeasure n κ m_top) := by
                unfold iteratedFaceMeasure iteratedBaseMeasure
                rw [lintegral_map hgr_m.ennreal_ofReal (continuous_iteratedParamFace n m_top).measurable,
                  lintegral_withDensity_eq_lintegral_mul _
                    (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
                        ENNReal.ofReal (iteratedFaceWeight κ m_top x.1) from
                      ((measurable_iteratedFaceWeight κ m_top).comp measurable_fst).ennreal_ofReal)
                    (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
                        ENNReal.ofReal (gr (iteratedParamFace n m_top a)) from
                      hgr_m.ennreal_ofReal.comp (continuous_iteratedParamFace n m_top).measurable)]
                rfl
          _ ≤ ∫⁻ z, ENNReal.ofReal (gr z) ∂μ := by
                dsimp [μ, iteratedHartogsMeasure]
                rw [lintegral_finsetSum_measure]
                exact finset_single_le_sum_ennreal Finset.univ
                  (fun ℓ : Fin n => ∫⁻ z, ENNReal.ofReal (gr z) ∂(iteratedFaceMeasure n κ ℓ))
                  (Finset.mem_univ m_top)
      exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hle_ind
    have hgr_int : Integrable gr μ := by
      have hp_int := hbm_int_pair (iteratedTopWitness n) htop_bm
      refine hp_int.norm.mono' hgr_m.aestronglyMeasurable ?_
      filter_upwards with z
      rw [hpt_gr z, Complex.norm_real]
    simp_rw [hpt_gr]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hgr_nn)]
    have hl_eq := ofReal_integral_eq_lintegral_ofReal hgr_int (Filter.Eventually.of_forall hgr_nn)
    have hint_pos : 0 < ∫ z, gr z ∂μ := by
      by_contra hc
      have h0 : ∫ z, gr z ∂μ = 0 := le_antisymm (not_lt.mp hc) (integral_nonneg hgr_nn)
      rw [h0, ENNReal.ofReal_zero] at hl_eq
      exact hl_gr_pos.ne hl_eq
    exact ⟨hint_pos, ⟨c_norm, hc_pos, m_sub, hmsub_pos, hsub_meas⟩⟩
  rcases htop_inner_and_sub with ⟨htop_in_pos, ⟨c_phi_lo, hcphi_pos, m_sub, hmsub_pos, hsub_meas⟩⟩
  set c_top_in : ℝ := ‖∫ z, iteratedTopWitness n z * star (phiMinIterated n κ z) ∂μ‖
  -- Clause (4): Divergence (`= ⊤`) for ALL `p ≥ iteratedPPlus n`!
  have hDivAbove : ∀ {p : ℝ}, iteratedPPlus n ≤ p →
      IsBoundedMeas (iteratedTopWitness n) ∧
        eLpNorm (iteratedRankOnePMin n κ (iteratedTopWitness n)) (ENNReal.ofReal p) μ = ⊤ := by
    intro p hp_ge
    refine ⟨htop_bm, ?_⟩
    have hp0 : 0 < p := by linarith
    have hSf_meas : Measurable (iteratedRankOnePMin n κ (iteratedTopWitness n)) :=
      measurable_const.mul hphi_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hl_top : ∫⁻ z, ‖iteratedRankOnePMin n κ (iteratedTopWitness n) z‖ₑ ^ p ∂μ = ⊤ := by
      have hc : ∫⁻ z, ‖iteratedRankOnePMin n κ (iteratedTopWitness n) z‖ₑ ^ p ∂μ =
          ENNReal.ofReal ((c_top_in * c_norm) ^ p) * ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ p ∂μ := by
        rw [← lintegral_const_mul _ (hpsi_meas.eNorm.pow_const p)]
        refine lintegral_congr fun z => ?_
        unfold iteratedRankOnePMin
        rw [← ofReal_norm, norm_mul, hphi_norm z, ← mul_assoc, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          Real.mul_rpow (by positivity) (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
      rw [hc, hpsi_div hp_ge,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) p)).ne']
    rw [hl_top, ENNReal.top_rpow_of_pos (by positivity)]
  -- Clause (2): Sharp upper blow-up across `2 ≤ p < iteratedPPlus n` using `iteratedTopWitness n`!
  -- Lower bound `∫⁻ ‖psiMinIterated n‖ₑ^p ∂μ ≥ C_face0 / (iteratedPPlus n - p)` from face `ℓ = 0`:
  have hpsi_lp_lower : ∃ C_f0 > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < iteratedPPlus n →
      ENNReal.ofReal (C_f0 / (iteratedPPlus n - p)) ≤ ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ p ∂μ := by
    let ℓ₀ : Fin n := ⟨0, by omega⟩
    -- On face `ℓ₀ = 0`, for `2 ≤ p < p_+(n)`:
    -- `B_m = -m.1 * p`, so `B_m + 2 * m.1 + 1`:
    -- for `0 < m < m_top` (`1 ≤ m.1 ≤ n - 2`): `0 < B_m + 2 * m.1 + 1 ≤ 2 * n + 1`, so factor `≥ 1 / (2n + 1)`!
    -- for `m = m_top` (`m.1 = n - 1`): `B_m + 2 * m.1 + 1 = (n - 1) * (iteratedPPlus n - p)`!
    set C_f0 : ℝ := (2 * Real.pi) ^ n * κ ℓ₀ *
      ((1 / (2 * (n : ℝ) + 1)) ^ n) * (1 / ((n : ℝ) - 1))
    have hCf0_pos : 0 < C_f0 :=
      mul_pos (mul_pos (mul_pos (by positivity) (hκ ℓ₀)) (by positivity)) (one_div_pos.mpr hnm1_pos)
    refine ⟨C_f0, hCf0_pos, fun {p} hp2 hp_lt => ?_⟩
    have hp0 : 0 < p := by linarith
    have hsub_pos : 0 < iteratedPPlus n - p := by linarith
    unfold psiMinIterated
    rw [lintegral_congr_ae (norm_iteratedMonomial_rpow_ae (alphaMinIterated n) hp0)]
    let β_p : Fin n → ℝ := fun j => p * (alphaMinIterated n j : ℝ)
    have hB_p : ∀ m : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) = -(m.1 : ℝ) * p := by
      intro m
      dsimp [β_p]; rw [← Finset.mul_sum]
      have hpart : Finset.univ.filter (fun j : Fin n => j ≤ m) =
          insert ⟨0, by omega⟩ (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]
        omega
      have hnot : (⟨0, by omega⟩ : Fin n) ∉
          Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m) := by simp
      rw [hpart, Finset.sum_insert hnot]
      unfold alphaMinIterated
      simp only [↓reduceIte, Int.cast_zero, zero_add]
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m),
          ((if j.1 = 0 then (0 : ℤ) else -1 : ℤ) : ℝ) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m), (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne0 : j.1 ≠ 0 := by omega
        simp [hne0]
      rw [hcongr, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m)).card = m.1 := by
        let f_bij : Fin m.1 → Fin n := fun i => ⟨i.1 + 1, by have := i.2; have := m.2; omega⟩
        have hbij : Finset.univ.filter (fun j : Fin n => 1 ≤ j.1 ∧ j ≤ m) =
            Finset.univ.map ⟨f_bij, fun a b hab => Fin.ext (by
              have := congrArg Fin.val hab; dsimp [f_bij] at this; omega)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.le_def]
          constructor
          · rintro ⟨hj1, hjm⟩
            refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            ext
            change (f_bij ⟨j.1 - 1, _⟩).1 = j.1
            dsimp only [f_bij]
            omega
          · rintro ⟨i, rfl⟩
            change 1 ≤ (f_bij i).1 ∧ (f_bij i).1 ≤ m.1
            dsimp only [f_bij]
            have := i.2
            omega
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard]; simp; ring
    have hcond_p : β_p ⟨0, by omega⟩ + 2 > 0 ∧
        ∀ m : Fin n, 1 ≤ m.1 →
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1 > 0 := by
      refine ⟨by dsimp [β_p, alphaMinIterated]; simp, fun m hm1 => ?_⟩
      rw [hB_p m]
      have hm_le : (m.1 : ℝ) ≤ (n : ℝ) - 1 := by
        have hlt : m.1 ≤ n - 1 := by omega
        have hr : (m.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hr
      unfold iteratedPPlus at hp_lt
      rw [lt_div_iff₀ hnm1_pos] at hp_lt
      have hprod_le : (m.1 : ℝ) * (p - 2) ≤ ((n : ℝ) - 1) * (p - 2) :=
        mul_le_mul_of_nonneg_right hm_le (by linarith)
      nlinarith
    rw [(iteratedHartogs_moment_iff_and_formula hn hκ β_p).2 hcond_p]
    apply ENNReal.ofReal_le_ofReal
    have hsum_ge : κ ℓ₀ *
        (∏ m : Fin n,
          if m < ℓ₀ then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 2)
          else if ℓ₀ < m then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1)
          else 1) ≤
        ∑ ℓ : Fin n, κ ℓ *
          ∏ m : Fin n,
            if m < ℓ then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 2)
            else if ℓ < m then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1)
            else 1 := by
      refine Finset.single_le_sum (fun ℓ _ => mul_nonneg (hκ ℓ).le (Finset.prod_nonneg fun m _ => ?_))
        (Finset.mem_univ ℓ₀)
      split_ifs with h1 h2
      · by_cases hm0 : m.1 = 0
        · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
          rw [hmeq, hB_p]; norm_num
        · exact (one_div_pos.mpr (by linarith [hcond_p.2 m (by omega)])).le
      · have hm1 : 1 ≤ m.1 := by have : ℓ.1 < m.1 := h2; omega
        exact (one_div_pos.mpr (hcond_p.2 m hm1)).le
      · exact zero_le_one
    -- Bound the `ℓ₀` product from below by separating `m_top`:
    have hprod_ℓ0 : ((1 / (2 * (n : ℝ) + 1)) ^ n) * (1 / ((n : ℝ) - 1)) / (iteratedPPlus n - p) ≤
        ∏ m : Fin n,
          if m < ℓ₀ then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 2)
          else if ℓ₀ < m then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1)
          else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
      have hmtop_gt : ℓ₀ < m_top := by rw [Fin.lt_def]; dsimp [ℓ₀, m_top]; omega
      have hmtop_not_lt : ¬(m_top < ℓ₀) := not_lt_of_gt hmtop_gt
      simp only [hmtop_not_lt, hmtop_gt, ↓reduceIte]
      have hmtop_den : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m_top), β_p j) +
          2 * (m_top.1 : ℝ) + 1 = ((n : ℝ) - 1) * (iteratedPPlus n - p) := by
        rw [hB_p m_top]
        have hm_val : (m_top.1 : ℝ) = (n : ℝ) - 1 := by
          dsimp [m_top]; rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hm_val]; unfold iteratedPPlus
        field_simp [hnm1_pos.ne']; ring
      rw [hmtop_den]
      have hrest_ge : (1 / (2 * (n : ℝ) + 1)) ^ n ≤
          ∏ m ∈ Finset.univ.erase m_top,
            (if m < ℓ₀ then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 2)
             else if ℓ₀ < m then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1)
             else 1) := by
        calc
          (1 / (2 * (n : ℝ) + 1)) ^ n
              ≤ (1 / (2 * (n : ℝ) + 1)) ^ (Finset.univ.erase m_top).card :=
                pow_le_pow_of_le_one (by positivity)
                  (one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq one_div_one)
                  (Finset.card_erase_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
          _ = ∏ _m ∈ Finset.univ.erase m_top, (1 / (2 * (n : ℝ) + 1)) := by rw [Finset.prod_const]
          _ ≤ _ := by
                refine finset_prod_le_prod_real _ (fun _ _ => by positivity) fun m _ => ?_
                have hnot_lt0 : ¬(m < ℓ₀) := by simp [Fin.lt_def, ℓ₀]
                simp only [hnot_lt0, ↓reduceIte]
                split_ifs with hgt0
                · have hm1 : 1 ≤ m.1 := by rw [Fin.lt_def] at hgt0; dsimp [ℓ₀] at hgt0; omega
                  have hpos_den := hcond_p.2 m hm1
                  have hle_den : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) +
                      2 * (m.1 : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
                    rw [hB_p m]
                    have hm_le_n : (m.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast m.2.le
                    have h1 : -(m.1 : ℝ) * p ≤ 0 := by
                      have : 0 ≤ (m.1 : ℝ) := Nat.cast_nonneg _
                      nlinarith
                    linarith
                  exact one_div_le_one_div_of_le hpos_den hle_den
                · exact one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq one_div_one
      calc
        ((1 / (2 * (n : ℝ) + 1)) ^ n) * (1 / ((n : ℝ) - 1)) / (iteratedPPlus n - p)
            = (1 / (((n : ℝ) - 1) * (iteratedPPlus n - p))) *
                ((1 / (2 * (n : ℝ) + 1)) ^ n) := by
              field_simp [hnm1_pos.ne', hsub_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hrest_ge (by positivity)
    calc
      C_f0 / (iteratedPPlus n - p)
          = (2 * Real.pi) ^ n *
              (κ ℓ₀ * (((1 / (2 * (n : ℝ) + 1)) ^ n) * (1 / ((n : ℝ) - 1)) /
                (iteratedPPlus n - p))) := by dsimp [C_f0]; ring
      _ ≤ (2 * Real.pi) ^ n *
            (κ ℓ₀ * ∏ m : Fin n,
              if m < ℓ₀ then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 2)
              else if ℓ₀ < m then 1 / ((∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β_p j) + 2 * (m.1 : ℝ) + 1)
              else 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ℓ0 (hκ ℓ₀).le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  rcases hpsi_lp_lower with ⟨C_f0, hCf0_pos, hpsi_lo_p⟩
  -- Upper bound `eLpNorm (iteratedTopWitness n) p μ ≤ ENNReal.ofReal B_top_lp` across `2 ≤ p < p_+(n)`:
  set m_univ : ℝ := max 1 (μ Set.univ).toReal
  have hmuniv_pos : 0 < m_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set B_top_lp : ℝ := ((2 : ℝ) ^ n) ^ n * m_univ
  have hBtop_pos : 0 < B_top_lp := by dsimp [B_top_lp]; positivity
  have htop_lp_le : ∀ {p : ℝ}, 1 ≤ p →
      eLpNorm (iteratedTopWitness n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B_top_lp := by
    intro p hp1
    have hp0 : 0 < p := by linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      htop_bm.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hpt_le : ∀ z : Fin n → ℂ, ‖iteratedTopWitness n z‖ ≤ ((2 : ℝ) ^ n) ^ n := by
      intro z
      unfold iteratedTopWitness; split_ifs with hz
      · unfold psiMinIterated iteratedMonomial alphaMinIterated
        rw [norm_prod]
        calc
          ∏ j : Fin n, ‖(z j) ^ (if j.1 = 0 then (0 : ℤ) else -1)‖
              ≤ ∏ _j : Fin n, (2 : ℝ) ^ n := by
                refine finset_prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun j _ => ?_
                split_ifs
                · simp; exact one_le_pow₀ (by norm_num)
                · rw [zpow_neg_one, norm_inv]
                  exact (inv_anti₀ (by positivity) (hz.2.2 j).1).trans_eq
                    (by rw [one_div, inv_pow, inv_inv])
          _ = ((2 : ℝ) ^ n) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · rw [norm_zero]; positivity
    have hl_le : ∫⁻ z, ‖iteratedTopWitness n z‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p * m_univ) := by
      calc
        ∫⁻ z, ‖iteratedTopWitness n z‖ₑ ^ p ∂μ
            ≤ ∫⁻ _z, ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p) ∂μ := by
              refine lintegral_mono fun z => ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hpt_le z) hp0.le)
        _ = ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p) * μ Set.univ := by simp
        _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p) * ENNReal.ofReal m_univ := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne]
              exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        _ = ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p * m_univ) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    calc
      (∫⁻ z, ‖iteratedTopWitness n z‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ (ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) ^ p * m_univ)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hl_le (by positivity)
      _ = ENNReal.ofReal ((((2 : ℝ) ^ n) ^ n) * m_univ ^ (1 / p)) := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity),
              Real.mul_rpow (by positivity) hmuniv_pos.le,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ ENNReal.ofReal B_top_lp := by
            apply ENNReal.ofReal_le_ofReal; dsimp [B_top_lp]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              m_univ ^ (1 / p) ≤ m_univ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (div_le_one hp0 |>.mpr hp1)
              _ = m_univ := Real.rpow_one _
  have htop_lp_pos : ∀ {p : ℝ}, 1 ≤ p →
      0 < eLpNorm (iteratedTopWitness n) (ENNReal.ofReal p) μ := by
    intro p hp1
    have hp0 : 0 < p := by linarith
    by_contra hc
    have h0 : eLpNorm (iteratedTopWitness n) (ENNReal.ofReal p) μ = 0 :=
      le_antisymm (not_lt.mp hc) zero_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top htop_bm.1.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at h0
    have hlz : ∫⁻ z, ‖iteratedTopWitness n z‖ₑ ^ p ∂μ = 0 :=
      ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right
        (fun h => not_lt_of_gt (one_div_pos.mpr hp0) h.2)).1
    have hae_pow : (fun z => ‖iteratedTopWitness n z‖ₑ ^ p) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff (htop_bm.1.eNorm.pow_const p)).mp hlz
    have hint0 : ∫ z, iteratedTopWitness n z * star (phiMinIterated n κ z) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_pow] with z hz
      change ‖iteratedTopWitness n z‖ₑ ^ p = 0 at hz
      have hnz : ‖iteratedTopWitness n z‖ₑ = 0 :=
        ((ENNReal.rpow_eq_zero_iff.mp hz).resolve_right (fun h => not_lt_of_gt hp0 h.2)).1
      rw [eNorm_eq_zero.mp hnz, zero_mul, Pi.zero_apply]
    have hc0 : c_top_in = 0 := by
      change ‖∫ z, iteratedTopWitness n z * star (phiMinIterated n κ z) ∂μ‖ = 0
      rw [hint0, norm_zero]
    exact htop_in_pos.ne' hc0
  set min_cf0 : ℝ := min 1 C_f0
  have hmin_cf0_pos : 0 < min_cf0 := lt_min zero_lt_one hCf0_pos
  set scale_lo : ℝ := min 1 ((iteratedPPlus n - 2) ^ (-iteratedBlowupExp n))
  have hscale_lo_pos : 0 < scale_lo :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  set c_plus : ℝ := (c_top_in * c_norm / B_top_lp) *
    (min_cf0 ^ (1 / (2 : ℝ))) * (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n))
  have hc_plus_pos : 0 < c_plus := by dsimp [c_plus]; positivity
  have hUpperBlowup : ∀ {p : ℝ}, 2 ≤ p → p < iteratedPPlus n →
      ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ := by
    intro p hp2 hp_lt
    have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    have hsub_pos : 0 < iteratedPPlus n - p := by linarith
    refine ⟨iteratedTopWitness n, htop_bm, htop_lp_pos hp1, ?_⟩
    have hSf_meas : Measurable (iteratedRankOnePMin n κ (iteratedTopWitness n)) :=
      measurable_const.mul hphi_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hSf_ge : ENNReal.ofReal
        (c_top_in * c_norm * (min_cf0 / (iteratedPPlus n - p)) ^ (1 / p)) ≤
        (∫⁻ z, ‖iteratedRankOnePMin n κ (iteratedTopWitness n) z‖ₑ ^ p ∂μ) ^ (1 / p) := by
      have hl_eq : ∫⁻ z, ‖iteratedRankOnePMin n κ (iteratedTopWitness n) z‖ₑ ^ p ∂μ =
          ENNReal.ofReal ((c_top_in * c_norm) ^ p) * ∫⁻ z, ‖psiMinIterated n z‖ₑ ^ p ∂μ := by
        rw [← lintegral_const_mul _ (hpsi_meas.eNorm.pow_const p)]
        refine lintegral_congr fun z => ?_
        unfold iteratedRankOnePMin
        rw [← ofReal_norm, norm_mul, hphi_norm z, ← mul_assoc, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          Real.mul_rpow (by positivity) (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
      have hl_ge : ENNReal.ofReal ((c_top_in * c_norm) ^ p * (min_cf0 / (iteratedPPlus n - p))) ≤
          ∫⁻ z, ‖iteratedRankOnePMin n κ (iteratedTopWitness n) z‖ₑ ^ p ∂μ := by
        rw [hl_eq, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine (ENNReal.ofReal_le_ofReal ?_).trans (hpsi_lo_p hp2 hp_lt)
        exact div_le_div_of_nonneg_right (min_le_right _ _) hsub_pos.le
      calc
        ENNReal.ofReal (c_top_in * c_norm * (min_cf0 / (iteratedPPlus n - p)) ^ (1 / p))
            = (ENNReal.ofReal ((c_top_in * c_norm) ^ p * (min_cf0 / (iteratedPPlus n - p)))) ^
                (1 / p) := by
              rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow hl_ge (by positivity)
    have hpow_ge : min_cf0 ^ (1 / (2 : ℝ)) *
        (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
        (iteratedPPlus n - p) ^ (-iteratedBlowupExp n) ≤
        (min_cf0 / (iteratedPPlus n - p)) ^ (1 / p) := by
      have h1 : min_cf0 ^ (1 / (2 : ℝ)) ≤ min_cf0 ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_ge hmin_cf0_pos (min_le_left _ _)
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2)
      have h2 : (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
          (iteratedPPlus n - p) ^ (-iteratedBlowupExp n) ≤
          (iteratedPPlus n - p) ^ (-(1 / p)) := by
        have hle1 : iteratedPPlus n - p ≤ 1 := by
          have hpp_le3 : iteratedPPlus n ≤ 3 := by
            unfold iteratedPPlus
            rw [div_le_iff₀ hnm1_pos]; linarith
          linarith
        have hexp_le : -(1 / p) ≤ -iteratedBlowupExp n := by
          rw [← hinv_pp]
          exact neg_le_neg (one_div_le_one_div_of_le hp0 hp_lt.le)
        have hrp := Real.rpow_le_rpow_of_exponent_ge hsub_pos hle1 hexp_le
        have hmax_le1 : 1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n) ≤ 1 :=
          div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) |>.mpr (le_max_left _ _)
        calc
          (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
              (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)
              ≤ 1 * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n) :=
                mul_le_mul_of_nonneg_right hmax_le1 (by positivity)
          _ ≤ (iteratedPPlus n - p) ^ (-(1 / p)) := by rw [one_mul]; exact hrp
      have hrhs_eq : (min_cf0 / (iteratedPPlus n - p)) ^ (1 / p) =
          min_cf0 ^ (1 / p) * (iteratedPPlus n - p) ^ (-(1 / p)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hmin_cf0_pos.le (inv_nonneg.mpr hsub_pos.le),
          Real.inv_rpow hsub_pos.le, ← Real.rpow_neg hsub_pos.le]
      rw [hrhs_eq]
      calc
        min_cf0 ^ (1 / (2 : ℝ)) *
            (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
            (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)
            = min_cf0 ^ (1 / (2 : ℝ)) *
                ((1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
                  (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) := by ring
        _ ≤ min_cf0 ^ (1 / p) * (iteratedPPlus n - p) ^ (-(1 / p)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
    calc
      ENNReal.ofReal (c_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
          eLpNorm (iteratedTopWitness n) (ENNReal.ofReal p) μ
          ≤ ENNReal.ofReal (c_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
              ENNReal.ofReal B_top_lp :=
            mul_le_mul_of_nonneg_left (htop_lp_le hp1) zero_le
      _ = ENNReal.ofReal
            (c_top_in * c_norm *
              (min_cf0 ^ (1 / (2 : ℝ)) *
                (1 / max 1 ((iteratedPPlus n - 2) ^ iteratedBlowupExp n)) *
                (iteratedPPlus n - p) ^ (-iteratedBlowupExp n))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [c_plus]; field_simp [hBtop_pos.ne']
      _ ≤ ENNReal.ofReal
            (c_top_in * c_norm * (min_cf0 / (iteratedPPlus n - p)) ^ (1 / p)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
      _ ≤ _ := hSf_ge
  -- Clause (3): Sharp lower blow-up across `iteratedPMinus n < p ≤ 2` via `selfAdjoint_lp_duality_iff`!
  have hP_map : ∀ f, IsBoundedMeas f →
      Measurable (iteratedRankOnePMin n κ f) ∧ Integrable (iteratedRankOnePMin n κ f) μ := by
    intro f hf
    exact ⟨measurable_const.mul hphi_meas, hphi_L1.const_mul _⟩
  set c_minus : ℝ := c_plus * ((iteratedPPlus n / (iteratedPMinus n - 1)) ^ (-iteratedBlowupExp n))
  have hc_minus_pos : 0 < c_minus := by
    dsimp [c_minus]
    exact mul_pos hc_plus_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
  have hLowerBlowup : ∀ {p M : ℝ}, iteratedPMinus n < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - iteratedPMinus n) ^ (-iteratedBlowupExp n) ≤ M := by
    intro p M hp_lo hp2 hM hbound
    have hp1 : 1 < p := hp_m_gt1.trans hp_lo
    have hpm1 : 0 < p - 1 := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'_ge2 : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ hpm1]; linarith
    have hp'_lt : p' < iteratedPPlus n := by
      dsimp [p']; rw [div_lt_iff₀ hpm1]
      unfold iteratedPMinus at hp_lo
      unfold iteratedPPlus
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [div_lt_iff₀ hn_pos] at hp_lo
      rw [mul_comm, ← mul_div_assoc, lt_div_iff₀ hnm1_pos]
      nlinarith
    have hdual := (selfAdjoint_lp_duality_iff μ (iteratedRankOnePMin n κ) hP_map hP_symm hp1 hM).mp hbound
    obtain ⟨f_w, hf_bm, hf_pos, hf_ge⟩ := hUpperBlowup hp'_ge2 hp'_lt
    have hf_fin : eLpNorm f_w (ENNReal.ofReal p') μ < ⊤ := hf_bm.eLpNorm_lt_top μ (by linarith)
    have hchain := hf_ge.trans (hdual f_w hf_bm)
    have hM_ge_p' : c_plus * (iteratedPPlus n - p') ^ (-iteratedBlowupExp n) ≤ M := by
      have hle_enn := (ENNReal.mul_le_mul_iff_left hf_pos.ne' hf_fin.ne).mp hchain
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp hle_enn
    -- Relate `iteratedPPlus n - p' ≤ (iteratedPPlus n / (iteratedPMinus n - 1)) * (p - iteratedPMinus n)`:
    have hdiff_le : iteratedPPlus n - p' ≤
        (iteratedPPlus n / (iteratedPMinus n - 1)) * (p - iteratedPMinus n) := by
      have hp_m1_pos : 0 < iteratedPMinus n - 1 := by linarith
      have hid : iteratedPPlus n - p' =
          ((iteratedPPlus n - 1) / (p - 1)) * (p - iteratedPMinus n) := by
        dsimp [p']
        rw [hp_m_conj]
        have hppm1 : iteratedPPlus n - 1 ≠ 0 := by linarith
        field_simp [hpm1.ne', hppm1]; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact div_le_div₀ (by linarith) (by linarith) hp_m1_pos (by linarith)
    have hb_pos : 0 < iteratedBlowupExp n := by rw [← hinv_pp]; positivity
    have hrp_ge : ((iteratedPPlus n / (iteratedPMinus n - 1)) * (p - iteratedPMinus n)) ^
        (-iteratedBlowupExp n) ≤ (iteratedPPlus n - p') ^ (-iteratedBlowupExp n) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hdiff_le hb_pos.le)
    rw [Real.mul_rpow (div_nonneg (by linarith) (by linarith)) (by linarith)] at hrp_ge
    calc
      c_minus * (p - iteratedPMinus n) ^ (-iteratedBlowupExp n)
          = c_plus * (((iteratedPPlus n / (iteratedPMinus n - 1)) ^ (-iteratedBlowupExp n)) *
              (p - iteratedPMinus n) ^ (-iteratedBlowupExp n)) := by dsimp [c_minus]; ring
      _ ≤ c_plus * (iteratedPPlus n - p') ^ (-iteratedBlowupExp n) :=
            mul_le_mul_of_nonneg_left hrp_ge hc_plus_pos.le
      _ ≤ M := hM_ge_p'
  exact ⟨⟨hphi_L2, hP_symm, hP_L2⟩, ⟨c_plus, hc_plus_pos, hUpperBlowup⟩,
    ⟨c_minus, hc_minus_pos, hLowerBlowup⟩, hDivAbove,
    ⟨c_norm, hc_pos, hphi_meas, fun _ => rfl, hbm_int_pair,
      ⟨c_phi_lo, hcphi_pos, m_sub, hmsub_pos, hsub_meas⟩⟩⟩

set_option maxHeartbeats 600000 in
private theorem iteratedRankOnePMin_orlicz_props_part {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ)
    {c_norm : ℝ} (hc_pos : 0 < c_norm)
    (hphi_def : ∀ z, phiMinIterated n κ z = (c_norm : ℂ) * psiMinIterated n z)
    (hbm_int_pair : ∀ f, IsBoundedMeas f →
      Integrable (fun z => f z * star (phiMinIterated n κ z)) (iteratedHartogsMeasure n κ)) :
    let μ := iteratedHartogsMeasure n κ
    let J : ℝ := 2 * (n : ℝ) - 1
    let D : ℝ := (n : ℝ) - 1
    let α : ℝ := ((J - D) / J + 1) / 2
    let c_rad_rest : ℝ := (2 * Real.pi) ^ n * κ ⟨0, by omega⟩ * ((1 / (2 * (n : ℝ) + 1)) ^ n)
    ∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ iteratedBetaCrit n →
      IsBoundedMeas (iteratedOrliczWitness n V) ∧
      (∫⁻ z, ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
          (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl ∧
      c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) ∂μ‖ := by
  intro μ J D α c_rad_rest
  obtain ⟨⟨hp_m_gt1, _, _⟩, _, _, _, _, _⟩ := iteratedHartogs_exponents_and_naive_refutation.1 hn
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpsi_meas : Measurable (psiMinIterated n) := measurable_iteratedMonomial _
  let m_top : Fin n := ⟨n - 1, by omega⟩
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hDJ : D < J := by dsimp [D, J]; linarith
  have hJD_pos : 0 < J - D := by linarith
  have hJ_pos : 0 < J := by linarith
  have hα_lo : (J - D) / J < α := by
    dsimp [α]; have : (J - D) / J < 1 := div_lt_one hJ_pos |>.mpr (by linarith); linarith
  have hα_hi : α < 1 := by
    dsimp [α]; have : (J - D) / J < 1 := div_lt_one hJ_pos |>.mpr (by linarith); linarith
  have hpm_JD : J / (J - D) = iteratedPMinus n := by
    dsimp [J, D]; unfold iteratedPMinus; congr 1; ring
  have hbc_JD : D / (J - D) = iteratedBetaCrit n := by
    dsimp [J, D]; unfold iteratedBetaCrit; congr 1; ring
  set C_orl : ℝ := (2 * Real.pi) ^ n * κ ⟨0, by omega⟩ *
    ((1 + (J - D)) ^ (D / (J - D)) / (α * (J / (J - D)) - 1)) + 1
  have hCorl_pos : 0 < C_orl := by
    dsimp [C_orl]
    have h1 : 1 < α * (J / (J - D)) := by
      have hid : (J - D) / J * (J / (J - D)) = 1 := by field_simp [hJ_pos.ne', hJD_pos.ne']
      rw [← hid]; exact mul_lt_mul_of_pos_right hα_lo (div_pos hJ_pos hJD_pos)
    have hden_pos : 0 < α * (J / (J - D)) - 1 := sub_pos.mpr h1
    have hκ0 : 0 < κ ⟨0, by omega⟩ := hκ _
    positivity
  have hcrad_pos : 0 < c_rad_rest := by
    have hκ0 : 0 < κ ⟨0, by omega⟩ := hκ _
    dsimp [c_rad_rest]; positivity
  refine ⟨C_orl, hCorl_pos, ?_⟩
  have horl_props : ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ iteratedBetaCrit n →
      IsBoundedMeas (iteratedOrliczWitness n V) ∧
      (∫⁻ z, ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
          (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl ∧
      c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) ∂μ‖ := by
    intro V β hV1 hβ0 hβ_hi
    have hV0 : 0 < V := zero_lt_one.trans hV1
    have hβ_jd : β ≤ D / (J - D) := by rwa [hbc_JD]
    obtain ⟨⟨B_g, hBg0, hg_B⟩, hpair_g, hmod_g⟩ :=
      general_radial_orlicz_counterexample hD_pos hDJ hα_lo hα_hi hV0 hβ0 hβ_jd
    let g_V : ℝ → ℝ := fun r =>
      let u := Real.log (1 / r)
      let v := Real.log (1 + u)
      if 0 < r ∧ r < 1 ∧ 0 < v ∧ v < V then
        r ^ (-(J - D)) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-α)
      else 0
    have hgV_meas : Measurable g_V := by
      dsimp [g_V]
      have hu : Measurable fun r : ℝ => Real.log (1 / r) :=
        Real.measurable_log.comp (measurable_const.div measurable_id)
      have hv : Measurable fun r : ℝ => Real.log (1 + Real.log (1 / r)) :=
        Real.measurable_log.comp (measurable_const.add hu)
      have hS1 : MeasurableSet {r : ℝ | (0 : ℝ) < r} := measurableSet_lt measurable_const measurable_id
      have hS2 : MeasurableSet {r : ℝ | r < (1 : ℝ)} := measurableSet_lt measurable_id measurable_const
      have hS3 : MeasurableSet {r : ℝ | (0 : ℝ) < Real.log (1 + Real.log (1 / r))} :=
        measurableSet_lt measurable_const hv
      have hS4 : MeasurableSet {r : ℝ | Real.log (1 + Real.log (1 / r)) < V} :=
        measurableSet_lt hv measurable_const
      have hSg : MeasurableSet {r : ℝ | 0 < r ∧ r < 1 ∧
          0 < Real.log (1 + Real.log (1 / r)) ∧ Real.log (1 + Real.log (1 / r)) < V} :=
        hS1.inter (hS2.inter (hS3.inter hS4))
      exact Measurable.ite hSg
        (((measurable_id.pow_const _).mul ((measurable_const.add hu).pow_const _)).mul
          ((measurable_const.add hv).pow_const _))
        measurable_const
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hfV_eq : ∀ z : Fin n → ℂ, iteratedOrliczWitness n V z =
        if ‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0 then
          (psiMinIterated n z / (‖psiMinIterated n z‖ : ℂ)) * (g_V ‖z m_top‖ : ℂ)
        else 0 := by
      intro z
      unfold iteratedOrliczWitness
      rw [dif_pos hn]
      dsimp only [g_V, J, D, α, j0, j1, m_top]
      by_cases h1 : ‖z ⟨0, by omega⟩‖ = ‖z ⟨1, by omega⟩‖ ∧ psiMinIterated n z ≠ 0
      · by_cases h2 : 0 < ‖z ⟨n - 1, by omega⟩‖ ∧ ‖z ⟨n - 1, by omega⟩‖ < 1 ∧
            0 < Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) ∧
            Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) < V
        · have hc_all : ‖z ⟨0, by omega⟩‖ = ‖z ⟨1, by omega⟩‖ ∧
              0 < ‖z ⟨n - 1, by omega⟩‖ ∧ ‖z ⟨n - 1, by omega⟩‖ < 1 ∧
              0 < Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) ∧
              Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) < V ∧
              psiMinIterated n z ≠ 0 :=
            ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
          rw [if_pos hc_all, if_pos h1, if_pos h2]
        · have hc_not : ¬(‖z ⟨0, by omega⟩‖ = ‖z ⟨1, by omega⟩‖ ∧
              0 < ‖z ⟨n - 1, by omega⟩‖ ∧ ‖z ⟨n - 1, by omega⟩‖ < 1 ∧
              0 < Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) ∧
              Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) < V ∧
              psiMinIterated n z ≠ 0) :=
            fun hc => h2 ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
          rw [if_neg hc_not, if_pos h1, if_neg h2]; simp
      · have hc_not : ¬(‖z ⟨0, by omega⟩‖ = ‖z ⟨1, by omega⟩‖ ∧
            0 < ‖z ⟨n - 1, by omega⟩‖ ∧ ‖z ⟨n - 1, by omega⟩‖ < 1 ∧
            0 < Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) ∧
            Real.log (1 + Real.log (1 / ‖z ⟨n - 1, by omega⟩‖)) < V ∧
            psiMinIterated n z ≠ 0) :=
          fun hc => h1 ⟨hc.1, hc.2.2.2.2.2⟩
        rw [if_neg hc_not, if_neg h1]
    have hfV_norm : ∀ z : Fin n → ℂ, ‖iteratedOrliczWitness n V z‖ =
        if ‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0 then g_V ‖z m_top‖ else 0 := by
      intro z; rw [hfV_eq z]
      split_ifs with hz
      · have hnz : 0 < ‖psiMinIterated n z‖ := norm_pos_iff.mpr hz.2
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnz,
          div_self hnz.ne', one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hg_B ‖z m_top‖).1]
      · simp
    have hSz : MeasurableSet {z : Fin n → ℂ | ‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0} :=
      (measurableSet_eq_fun (measurable_pi_apply j0).norm (measurable_pi_apply j1).norm).inter
        (measurableSet_eq_fun hpsi_meas measurable_const).compl
    have hfV_bm : IsBoundedMeas (iteratedOrliczWitness n V) := by
      have hm_f : Measurable (iteratedOrliczWitness n V) := by
        rw [funext hfV_eq]
        exact Measurable.ite hSz
          ((hpsi_meas.div (Complex.measurable_ofReal.comp hpsi_meas.norm)).mul
            (Complex.measurable_ofReal.comp (hgV_meas.comp (measurable_pi_apply m_top).norm)))
          measurable_const
      refine ⟨hm_f, B_g, hBg0.le, fun z => ?_⟩
      rw [hfV_norm z]; split_ifs
      · exact (hg_B ‖z m_top‖).2
      · exact hBg0.le
    -- Face behavior of `iteratedParamFace n ℓ x` for `x.1 ∈ (0, 1)^n`:
    -- If `ℓ ≠ j0`, `‖z j0‖ < ‖z j1‖`, so `iteratedOrliczWitness` vanishes;
    -- If `ℓ = j0`, `‖z j0‖ = ‖z j1‖`, `psiMinIterated n z ≠ 0`, and `‖z m_top‖ = x.1 m_top`!
    have hon_face : ∀ (ℓ : Fin n) {r θ : Fin n → ℝ}, (∀ m : Fin n, r m ∈ Ioo (0 : ℝ) 1) →
        let z := iteratedParamFace n ℓ (r, θ)
        (ℓ ≠ j0 → ¬(‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0)) ∧
        (ℓ = j0 → (‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0) ∧ ‖z m_top‖ = r m_top ∧
          r m_top ^ (-D) ≤ ‖psiMinIterated n z‖) := by
      intro ℓ r θ hr z
      have hgeom := iteratedParamFace_geometry ℓ hr (θ := θ)
      constructor
      · intro hne hc
        have hlt := (hgeom.2.1 j0 (by dsimp [j0]; omega)).2.2 hne.symm
        exact hlt.ne hc.1
      · intro heq
        subst heq
        have heq01 := ((hgeom.2.1 j0 (by dsimp [j0]; omega)).2.1 rfl).1
        have hpsi_ge : r m_top ^ (-D) ≤ ‖psiMinIterated n z‖ := by
          unfold psiMinIterated iteratedMonomial alphaMinIterated
          rw [norm_prod]
          have hmtop_eq : ‖z m_top‖ = r m_top := by
            rw [(hgeom.1 m_top).1]
            unfold iteratedFaceRadius
            have hsing : Finset.univ.filter (fun m : Fin n => m_top ≤ m) = {m_top} := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.le_def, Fin.ext_iff, m_top]
              have hm_lt := m.2
              omega
            have hne_top : m_top ≠ j0 := by
              intro hc; have := congrArg Fin.val hc; dsimp [m_top, j0] at this; omega
            rw [hsing, Finset.prod_singleton, if_neg hne_top]
          have hle_top : ∀ j : Fin n, 1 ≤ j.1 → ‖z j‖ ≤ r m_top := by
            intro j _
            rw [(hgeom.1 j).1]
            unfold iteratedFaceRadius
            have hm_in : m_top ∈ Finset.univ.filter (fun m : Fin n => j ≤ m) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, m_top]
              have := j.2; omega
            rw [← Finset.insert_erase hm_in, Finset.prod_insert (Finset.notMem_erase _ _)]
            have hne_top : m_top ≠ j0 := by
              intro hc; have := congrArg Fin.val hc; dsimp [m_top, j0] at this; omega
            rw [if_neg hne_top]
            have hrest_le1 : ∏ m ∈ (Finset.univ.filter (fun m : Fin n => j ≤ m)).erase m_top,
                (if m = j0 then 1 else r m) ≤ 1 := by
              refine finset_prod_le_one_real _ (fun m _ => ?_) fun m _ => ?_
              · split_ifs; exact zero_le_one; exact (hr m).1.le
              · split_ifs; exact le_rfl; exact (hr m).2.le
            nlinarith [(hr m_top).1]
          calc
            r m_top ^ (-D) = ((r m_top)⁻¹) ^ (n - 1) := by
              dsimp [D]
              rw [Real.rpow_neg (hr m_top).1.le, ← Real.inv_rpow (hr m_top).1.le]
              have hc_n : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hc_n, Real.rpow_natCast]
            _ = ∏ j : Fin n, (if j.1 = 0 then (1 : ℝ) else (r m_top)⁻¹) := by
              have hpart : (Finset.univ : Finset (Fin n)) =
                  insert j0 (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1)) := by
                ext j
                simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
                refine ⟨fun _ => ?_, fun _ => trivial⟩
                by_cases hj : j.1 = 0
                · left; exact Fin.ext (by dsimp [j0]; exact hj)
                · right; omega
              have hnot : j0 ∉ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1) := by
                simp [j0]
              rw [hpart, Finset.prod_insert hnot]
              simp only [j0, ↓reduceIte, one_mul]
              have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1),
                  (if j.1 = 0 then (1 : ℝ) else (r m_top)⁻¹) =
                  ∏ _j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.1), (r m_top)⁻¹ := by
                refine Finset.prod_congr rfl fun j hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hne0 : j.1 ≠ 0 := by omega
                simp [hne0]
              rw [hcongr, Finset.prod_const]
              have hcard : (Finset.univ.filter (fun j : Fin n => 1 ≤ j.1)).card = n - 1 := by
                have h1 := Finset.card_insert_of_notMem hnot
                rw [← hpart, Finset.card_univ, Fintype.card_fin] at h1
                omega
              rw [hcard]
            _ ≤ ∏ j : Fin n, ‖(z j) ^ (if j.1 = 0 then (0 : ℤ) else -1)‖ := by
              refine finset_prod_le_prod_real _ (fun j _ => ?_) fun j _ => ?_
              · split_ifs; exact zero_le_one; exact inv_nonneg.mpr (hr m_top).1.le
              · split_ifs with hj0
                · simp
                · rw [zpow_neg_one, norm_inv]
                  exact inv_anti₀ (hgeom.1 j).2.1 (hle_top j (by omega))
        have hpsi_pos_z : 0 < ‖psiMinIterated n z‖ :=
          (Real.rpow_pos_of_pos (hr m_top).1 _).trans_le hpsi_ge
        have hmtop_eq : ‖z m_top‖ = r m_top := by
          rw [(hgeom.1 m_top).1]
          unfold iteratedFaceRadius
          have hsing : Finset.univ.filter (fun m : Fin n => m_top ≤ m) = {m_top} := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_def, Fin.ext_iff, m_top]
            have hm_lt := m.2
            omega
          have hne_top : m_top ≠ j0 := by
            intro hc; have := congrArg Fin.val hc; dsimp [m_top, j0] at this; omega
          rw [hsing, Finset.prod_singleton, if_neg hne_top]
        exact ⟨⟨heq01, norm_ne_zero_iff.mp hpsi_pos_z.ne'⟩, hmtop_eq, hpsi_ge⟩
    -- Modular upper bound `≤ C_orl`:
    have hmod_le_C : (∫⁻ z, ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
        (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl := by
      have hp_m0 : 0 < iteratedPMinus n := by linarith
      let M_fn : (Fin n → ℂ) → ℝ≥0∞ := fun z =>
        ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
          (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β)
      have hM_meas : Measurable M_fn :=
        ((hfV_bm.1.norm.pow_const _).mul
          ((measurable_const.add (measurable_posLog'.comp hfV_bm.1.norm)).pow_const _)).ennreal_ofReal
      dsimp [μ, iteratedHartogsMeasure]
      rw [lintegral_finsetSum_measure]
      have hoff_zero : ∀ ℓ : Fin n, ℓ ≠ j0 →
          ∫⁻ z, M_fn z ∂(iteratedFaceMeasure n κ ℓ) = 0 := by
        intro ℓ hne
        unfold iteratedFaceMeasure iteratedBaseMeasure
        rw [lintegral_map hM_meas (continuous_iteratedParamFace n ℓ).measurable,
          lintegral_withDensity_eq_lintegral_mul _
            (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
                ENNReal.ofReal (iteratedFaceWeight κ ℓ x.1) from
              ((measurable_iteratedFaceWeight κ ℓ).comp measurable_fst).ennreal_ofReal)
            (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
                M_fn (iteratedParamFace n ℓ a) from
              hM_meas.comp (continuous_iteratedParamFace n ℓ).measurable)]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_iteratedRadMeasure_mem_Ioo n)] with x hx
        dsimp [M_fn]
        rw [hfV_norm, if_neg ((hon_face ℓ hx (θ := x.2)).1 hne),
          Real.zero_rpow hp_m0.ne', zero_mul, ENNReal.ofReal_zero, mul_zero]
      rw [Finset.sum_eq_single j0 (fun ℓ _ hne => hoff_zero ℓ hne)
        (fun hnot => (hnot (Finset.mem_univ j0)).elim)]
      -- Evaluate `ℓ = j0`:
      unfold iteratedFaceMeasure iteratedBaseMeasure
      rw [lintegral_map hM_meas (continuous_iteratedParamFace n j0).measurable,
        lintegral_withDensity_eq_lintegral_mul _
          (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
              ENNReal.ofReal (iteratedFaceWeight κ j0 x.1) from
            ((measurable_iteratedFaceWeight κ j0).comp measurable_fst).ennreal_ofReal)
          (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
              M_fn (iteratedParamFace n j0 a) from
            hM_meas.comp (continuous_iteratedParamFace n j0).measurable)]
      let h_1d : Fin n → ℝ → ℝ≥0∞ := fun m t =>
        if m = m_top then
          ENNReal.ofReal ((g_V t) ^ (J / (J - D)) * (1 + Real.posLog (g_V t)) ^ β * t ^ (J - 1))
        else ENNReal.ofReal 1
      have hh1d_meas : ∀ m : Fin n, Measurable (h_1d m) := fun m => by
        dsimp [h_1d]; split_ifs
        · exact (((hgV_meas.pow_const _).mul
            ((measurable_const.add (measurable_posLog'.comp hgV_meas)).pow_const _)).mul
              (measurable_id.pow_const _)).ennreal_ofReal
        · exact measurable_const
      have hae_le : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)),
          ENNReal.ofReal (iteratedFaceWeight κ j0 x.1) *
              M_fn (iteratedParamFace n j0 x) ≤
            (ENNReal.ofReal (κ j0) * ∏ m : Fin n, h_1d m (x.1 m)) * 1 := by
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_iteratedRadMeasure_mem_Ioo n)] with x hx
        obtain ⟨hcond_0, hmtop_r, _⟩ := (hon_face j0 hx (θ := x.2)).2 rfl
        rw [mul_one]
        dsimp [M_fn]
        rw [hfV_norm, if_pos hcond_0, hmtop_r, ← hpm_JD]
        unfold iteratedFaceWeight
        rw [ENNReal.ofReal_mul (hκ j0).le, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
        have hmtop_gt : j0 < m_top := by rw [Fin.lt_def]; dsimp [j0, m_top]; omega
        have hmtop_not_lt : ¬(m_top < j0) := not_lt_of_gt hmtop_gt
        have hrest_le1 : ∏ m ∈ Finset.univ.erase m_top,
            (if m < j0 then (x.1 m) ^ (2 * m.1 + 1)
             else if j0 < m then (x.1 m) ^ (2 * m.1) else 1) ≤ 1 := by
          refine finset_prod_le_one_real _ (fun m _ => ?_) fun m _ => ?_
          · split_ifs
            · exact pow_nonneg (hx m).1.le _
            · exact pow_nonneg (hx m).1.le _
            · exact zero_le_one
          · split_ifs
            · exact pow_le_one₀ (hx m).1.le (hx m).2.le
            · exact pow_le_one₀ (hx m).1.le (hx m).2.le
            · exact le_rfl
        have hrest_nn : 0 ≤ ∏ m ∈ Finset.univ.erase m_top,
            (if m < j0 then (x.1 m) ^ (2 * m.1 + 1)
             else if j0 < m then (x.1 m) ^ (2 * m.1) else 1) := by
          refine Finset.prod_nonneg fun m _ => ?_
          split_ifs
          · exact pow_nonneg (hx m).1.le _
          · exact pow_nonneg (hx m).1.le _
          · exact zero_le_one
        simp only [hmtop_not_lt, hmtop_gt, ↓reduceIte]
        have hpow_J : (x.1 m_top) ^ (2 * m_top.1) = (x.1 m_top) ^ (J - 1) := by
          rw [← Real.rpow_natCast (x.1 m_top) (2 * m_top.1)]
          congr 1; dsimp [J, m_top]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
        have hprod_h1d : ∏ m : Fin n, h_1d m (x.1 m) = h_1d m_top (x.1 m_top) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
          have h1s : ∏ m ∈ Finset.univ.erase m_top, h_1d m (x.1 m) = 1 := by
            refine Finset.prod_eq_one fun m hm => ?_
            have hne : m ≠ m_top := Finset.ne_of_mem_erase hm
            dsimp [h_1d]; rw [if_neg hne, ENNReal.ofReal_one]
          rw [h1s, mul_one]
        rw [hprod_h1d]
        dsimp [h_1d]; rw [if_pos rfl, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (hx m_top).1.le _) hrest_nn)]
        apply ENNReal.ofReal_le_ofReal
        have hmod_pt_nn : 0 ≤ (g_V (x.1 m_top)) ^ (J / (J - D)) *
            (1 + Real.posLog (g_V (x.1 m_top))) ^ β :=
          mul_nonneg (Real.rpow_nonneg (hg_B _).1 _)
            (Real.rpow_nonneg (by linarith [@Real.posLog_nonneg (g_V (x.1 m_top))]) _)
        calc
          ((x.1 m_top) ^ (2 * m_top.1) * _) * _
              ≤ ((x.1 m_top) ^ (2 * m_top.1) * 1) *
                  ((g_V (x.1 m_top)) ^ (J / (J - D)) *
                    (1 + Real.posLog (g_V (x.1 m_top))) ^ β) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrest_le1 (pow_nonneg (hx m_top).1.le _)) hmod_pt_nn
          _ = (g_V (x.1 m_top)) ^ (J / (J - D)) *
                (1 + Real.posLog (g_V (x.1 m_top))) ^ β * (x.1 m_top) ^ (J - 1) := by
                rw [hpow_J]; ring
      refine (lintegral_mono_ae hae_le).trans ?_
      have hm_rad_prod : Measurable fun r : Fin n → ℝ =>
          ENNReal.ofReal (κ j0) * ∏ m : Fin n, h_1d m (r m) :=
        measurable_const.mul (Finset.measurable_prod Finset.univ fun m _ =>
          (hh1d_meas m).comp (measurable_pi_apply m))
      rw [lintegral_prod_mul hm_rad_prod.aemeasurable aemeasurable_const,
        lintegral_const_mul _ (show Measurable fun r : Fin n → ℝ => ∏ m : Fin n, h_1d m (r m) from
          Finset.measurable_prod Finset.univ fun m _ =>
            (hh1d_meas m).comp (measurable_pi_apply m))]
      have hang_univ : ∫⁻ _θ, (1 : ℝ≥0∞) ∂(iteratedAngMeasure n) =
          ENNReal.ofReal ((2 * Real.pi) ^ n) := by
        rw [lintegral_one]
        unfold iteratedAngMeasure
        rw [Measure.pi_univ]
        have h1d : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ =
            ENNReal.ofReal (2 * Real.pi) := by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
            sub_neg_eq_add, ← two_mul]
        simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (ENNReal.ofReal_pow (by positivity) n).symm
      rw [hang_univ]
      unfold iteratedRadMeasure
      rw [lintegral_pi_prod _ h_1d hh1d_meas,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
      have hrest_1 : ∏ m ∈ Finset.univ.erase m_top,
          (∫⁻ t in Ioo (0 : ℝ) 1, h_1d m t) = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hne : m ≠ m_top := Finset.ne_of_mem_erase hm
        simp only [h_1d, hne, ↓reduceIte, ENNReal.ofReal_one]
        simp [Real.volume_Ioo]
      rw [hrest_1, mul_one]
      simp only [h_1d, ↓reduceIte]
      have h1_gt : 1 < α * (J / (J - D)) := by
        have hid : (J - D) / J * (J / (J - D)) = 1 := by field_simp [hJ_pos.ne', hJD_pos.ne']
        rw [← hid]; exact mul_lt_mul_of_pos_right hα_lo (div_pos hJ_pos hJD_pos)
      calc
        (ENNReal.ofReal (κ j0) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((g_V t) ^ (J / (J - D)) * (1 + Real.posLog (g_V t)) ^ β * t ^ (J - 1))) *
          ENNReal.ofReal ((2 * Real.pi) ^ n)
            ≤ (ENNReal.ofReal (κ j0) *
                ENNReal.ofReal ((1 + (J - D)) ^ (D / (J - D)) / (α * (J / (J - D)) - 1))) *
              ENNReal.ofReal ((2 * Real.pi) ^ n) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod_g zero_le) zero_le
        _ ≤ ENNReal.ofReal C_orl := by
              have hden_pos : 0 < α * (J / (J - D)) - 1 := sub_pos.mpr h1_gt
              have hκ0 : 0 < κ j0 := hκ j0
              rw [← ENNReal.ofReal_mul (hκ j0).le, ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              dsimp [C_orl]; linarith
    -- Inner product lower bound:
    have hinner_ge : c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) ∂μ‖ := by
      let gr_in : (Fin n → ℂ) → ℝ := fun z =>
        if ‖z j0‖ = ‖z j1‖ ∧ psiMinIterated n z ≠ 0 then
          c_norm * g_V ‖z m_top‖ * ‖psiMinIterated n z‖
        else 0
      have hgrin_m : Measurable gr_in :=
        Measurable.ite hSz
          (((hgV_meas.comp (measurable_pi_apply m_top).norm).const_mul c_norm).mul hpsi_meas.norm)
          measurable_const
      have hgrin_nn : ∀ z, 0 ≤ gr_in z := fun z => by
        dsimp [gr_in]; split_ifs
        · exact mul_nonneg (mul_nonneg hc_pos.le (hg_B _).1) (norm_nonneg _)
        · exact le_rfl
      have hpt_in : ∀ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) =
          (gr_in z : ℂ) := by
        intro z
        rw [hfV_eq z, hphi_def z]; dsimp [gr_in]
        split_ifs with hz
        · have hnz : (‖psiMinIterated n z‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.2)
          simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
          calc
            (psiMinIterated n z / (‖psiMinIterated n z‖ : ℂ)) * (g_V ‖z m_top‖ : ℂ) *
                ((c_norm : ℂ) * (starRingEnd ℂ) (psiMinIterated n z))
                = (c_norm : ℂ) * (g_V ‖z m_top‖ : ℂ) *
                    ((psiMinIterated n z * (starRingEnd ℂ) (psiMinIterated n z)) /
                      (‖psiMinIterated n z‖ : ℂ)) := by ring
            _ = (c_norm : ℂ) * (g_V ‖z m_top‖ : ℂ) *
                  (((‖psiMinIterated n z‖ : ℂ) ^ 2) / (‖psiMinIterated n z‖ : ℂ)) := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
            _ = (c_norm : ℂ) * (g_V ‖z m_top‖ : ℂ) * (‖psiMinIterated n z‖ : ℂ) := by
                  congr 1; field_simp [hnz]
            _ = ((c_norm * g_V ‖z m_top‖ * ‖psiMinIterated n z‖ : ℝ) : ℂ) := by push_cast; ring
        · simp
      have hgrin_int : Integrable gr_in μ := by
        have hp_int := hbm_int_pair (iteratedOrliczWitness n V) hfV_bm
        refine hp_int.norm.mono' hgrin_m.aestronglyMeasurable ?_
        filter_upwards with z
        rw [hpt_in z, Complex.norm_real]
      have hl_ge : ENNReal.ofReal (c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α))) ≤
          ∫⁻ z, ENNReal.ofReal (gr_in z) ∂μ := by
        have hle_j0 : ∫⁻ z, ENNReal.ofReal (gr_in z) ∂(iteratedFaceMeasure n κ j0) ≤
            ∫⁻ z, ENNReal.ofReal (gr_in z) ∂μ := by
          dsimp [μ, iteratedHartogsMeasure]
          rw [lintegral_finsetSum_measure]
          exact finset_single_le_sum_ennreal Finset.univ
            (fun ℓ : Fin n => ∫⁻ z, ENNReal.ofReal (gr_in z) ∂(iteratedFaceMeasure n κ ℓ))
            (Finset.mem_univ j0)
        refine le_trans ?_ hle_j0
        unfold iteratedFaceMeasure iteratedBaseMeasure
        rw [lintegral_map hgrin_m.ennreal_ofReal (continuous_iteratedParamFace n j0).measurable,
          lintegral_withDensity_eq_lintegral_mul _
            (show Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
                ENNReal.ofReal (iteratedFaceWeight κ j0 x.1) from
              ((measurable_iteratedFaceWeight κ j0).comp measurable_fst).ennreal_ofReal)
            (show Measurable fun a : (Fin n → ℝ) × (Fin n → ℝ) =>
                ENNReal.ofReal (gr_in (iteratedParamFace n j0 a)) from
              hgrin_m.ennreal_ofReal.comp (continuous_iteratedParamFace n j0).measurable)]
        let q_1d : Fin n → ℝ → ℝ≥0∞ := fun m t =>
          if m = m_top then ENNReal.ofReal (g_V t * t ^ (-D) * t ^ (J - 1))
          else if j0 < m then ENNReal.ofReal (t ^ (2 * m.1))
          else ENNReal.ofReal 1
        have hq1d_meas : ∀ m : Fin n, Measurable (q_1d m) := fun m => by
          dsimp [q_1d]; split_ifs
          · exact (((hgV_meas.mul (measurable_id.pow_const _)).mul
              (measurable_id.pow_const _)).ennreal_ofReal)
          · exact (measurable_id.pow_const _).ennreal_ofReal
          · exact measurable_const
        have hae_ge : ∀ᵐ x ∂((iteratedRadMeasure n).prod (iteratedAngMeasure n)),
            (ENNReal.ofReal (κ j0 * c_norm) * ∏ m : Fin n, q_1d m (x.1 m)) * 1 ≤
              ENNReal.ofReal (iteratedFaceWeight κ j0 x.1) *
                ENNReal.ofReal (gr_in (iteratedParamFace n j0 x)) := by
          filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_iteratedRadMeasure_mem_Ioo n)] with x hx
          obtain ⟨hcond_0, hmtop_r, hpsi_ge_r⟩ := (hon_face j0 hx (θ := x.2)).2 rfl
          rw [mul_one]
          dsimp [gr_in]
          rw [if_pos hcond_0, hmtop_r]
          have hw_nn : 0 ≤ iteratedFaceWeight κ j0 x.1 := by
            unfold iteratedFaceWeight
            refine mul_nonneg (hκ j0).le (Finset.prod_nonneg fun m _ => ?_)
            split_ifs
            · exact pow_nonneg (hx m).1.le _
            · exact pow_nonneg (hx m).1.le _
            · exact zero_le_one
          rw [← ENNReal.ofReal_mul hw_nn]
          have hq_prod_eq : ENNReal.ofReal (κ j0 * c_norm) * ∏ m : Fin n, q_1d m (x.1 m) =
              ENNReal.ofReal (κ j0 * c_norm *
                ((∏ m ∈ Finset.univ.erase m_top,
                    if m < j0 then (x.1 m) ^ (2 * m.1 + 1)
                    else if j0 < m then (x.1 m) ^ (2 * m.1) else 1) *
                  (g_V (x.1 m_top) * (x.1 m_top) ^ (-D) * (x.1 m_top) ^ (J - 1)))) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
            have hrest_ofReal : ∀ s : Finset (Fin n), m_top ∉ s →
                (∏ m ∈ s, q_1d m (x.1 m)) =
                  ENNReal.ofReal (∏ m ∈ s,
                    if m < j0 then (x.1 m) ^ (2 * m.1 + 1)
                    else if j0 < m then (x.1 m) ^ (2 * m.1) else 1) := by
              intro s hs_not
              induction s using Finset.induction_on with
              | empty => simp
              | @insert m₀ s hm₀ ih =>
                  have hm₀_ne : m₀ ≠ m_top := fun hc => hs_not (hc ▸ Finset.mem_insert_self _ _)
                  have hs_not' : m_top ∉ s := fun hc => hs_not (Finset.mem_insert_of_mem hc)
                  rw [Finset.prod_insert hm₀, ih hs_not', Finset.prod_insert hm₀]
                  have hnot_lt0 : ¬(m₀ < j0) := by simp [Fin.lt_def, j0]
                  dsimp [q_1d]; rw [if_neg hm₀_ne]
                  simp only [hnot_lt0, ↓reduceIte]
                  split_ifs with hgt
                  · rw [← ENNReal.ofReal_mul (pow_nonneg (hx m₀).1.le _)]
                  · rw [ENNReal.ofReal_one, one_mul, one_mul]
            rw [hrest_ofReal _ (Finset.notMem_erase _ _)]
            dsimp [q_1d]; rw [if_pos rfl]
            have hr_nn : 0 ≤ g_V (x.1 m_top) * (x.1 m_top) ^ (-D) * (x.1 m_top) ^ (J - 1) :=
              mul_nonneg (mul_nonneg (hg_B _).1 (Real.rpow_nonneg (hx m_top).1.le _))
                (Real.rpow_nonneg (hx m_top).1.le _)
            have hkc_nn : 0 ≤ κ j0 * c_norm := mul_nonneg (hκ j0).le hc_pos.le
            rw [← ENNReal.ofReal_mul hr_nn, ← ENNReal.ofReal_mul hkc_nn]
            congr 1; ring
          rw [hq_prod_eq]
          apply ENNReal.ofReal_le_ofReal
          unfold iteratedFaceWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
          have hmtop_gt : j0 < m_top := by rw [Fin.lt_def]; dsimp [j0, m_top]; omega
          have hmtop_not_lt : ¬(m_top < j0) := not_lt_of_gt hmtop_gt
          simp only [hmtop_not_lt, hmtop_gt, ↓reduceIte]
          have hpow_J : (x.1 m_top) ^ (2 * m_top.1) = (x.1 m_top) ^ (J - 1) := by
            rw [← Real.rpow_natCast (x.1 m_top) (2 * m_top.1)]
            congr 1; dsimp [J, m_top]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
          rw [hpow_J]
          have hrest_nn : 0 ≤ ∏ m ∈ Finset.univ.erase m_top,
              (if m < j0 then (x.1 m) ^ (2 * m.1 + 1)
               else if j0 < m then (x.1 m) ^ (2 * m.1) else 1) := by
            refine Finset.prod_nonneg fun m _ => ?_
            split_ifs
            · exact pow_nonneg (hx m).1.le _
            · exact pow_nonneg (hx m).1.le _
            · exact zero_le_one
          calc
            κ j0 * c_norm *
                ((∏ m ∈ Finset.univ.erase m_top, _) *
                  (g_V (x.1 m_top) * (x.1 m_top) ^ (-D) * (x.1 m_top) ^ (J - 1)))
                = κ j0 * c_norm * (∏ m ∈ Finset.univ.erase m_top, _) *
                    (x.1 m_top) ^ (J - 1) * g_V (x.1 m_top) * (x.1 m_top) ^ (-D) := by ring
            _ ≤ κ j0 * c_norm * (∏ m ∈ Finset.univ.erase m_top, _) *
                  (x.1 m_top) ^ (J - 1) * g_V (x.1 m_top) *
                  ‖psiMinIterated n (iteratedParamFace n j0 x)‖ :=
                mul_le_mul_of_nonneg_left hpsi_ge_r
                  (mul_nonneg
                    (mul_nonneg (mul_nonneg (mul_nonneg (hκ j0).le hc_pos.le) hrest_nn)
                      (Real.rpow_nonneg (hx m_top).1.le _))
                    (hg_B _).1)
            _ = _ := by ring
        refine le_trans ?_ (lintegral_mono_ae hae_ge)
        have hm_qprod : Measurable fun r : Fin n → ℝ =>
            ENNReal.ofReal (κ j0 * c_norm) * ∏ m : Fin n, q_1d m (r m) :=
          measurable_const.mul (Finset.measurable_prod Finset.univ fun m _ =>
            (hq1d_meas m).comp (measurable_pi_apply m))
        rw [lintegral_prod_mul hm_qprod.aemeasurable aemeasurable_const,
          lintegral_const_mul _ (show Measurable fun r : Fin n → ℝ => ∏ m : Fin n, q_1d m (r m) from
            Finset.measurable_prod Finset.univ fun m _ =>
              (hq1d_meas m).comp (measurable_pi_apply m))]
        have hang_univ : ∫⁻ _θ, (1 : ℝ≥0∞) ∂(iteratedAngMeasure n) =
            ENNReal.ofReal ((2 * Real.pi) ^ n) := by
          rw [lintegral_one]
          unfold iteratedAngMeasure
          rw [Measure.pi_univ]
          have h1d : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ =
              ENNReal.ofReal (2 * Real.pi) := by
            rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
              sub_neg_eq_add, ← two_mul]
          simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact (ENNReal.ofReal_pow (by positivity) n).symm
        rw [hang_univ]
        unfold iteratedRadMeasure
        rw [lintegral_pi_prod _ q_1d hq1d_meas,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_top)]
        have htop_int : ∫⁻ t in Ioo (0 : ℝ) 1, q_1d m_top t =
            ENNReal.ofReal (((1 + V) ^ (1 - α) - 1) / (1 - α)) := by
          simp only [q_1d, ↓reduceIte]
          have hexp_gt : J - 1 - D > -1 := by linarith
          have hint_rad : IntegrableOn (fun r : ℝ => g_V r * r ^ (-D) * r ^ (J - 1))
              (Ioo (0 : ℝ) 1) := by
            refine (((integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp_gt).const_mul B_g).mono'
              (((hgV_meas.mul (measurable_id.pow_const _)).mul
                (measurable_id.pow_const _)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hg_B r).1
              (Real.rpow_nonneg hr.1.le _)) (Real.rpow_nonneg hr.1.le _))]
            calc
              g_V r * r ^ (-D) * r ^ (J - 1)
                  = g_V r * (r ^ (-D) * r ^ (J - 1)) := by ring
              _ ≤ B_g * (r ^ (-D) * r ^ (J - 1)) :=
                  mul_le_mul_of_nonneg_right (hg_B r).2
                    (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hr.1.le _))
              _ = B_g * r ^ (J - 1 - D) := by rw [← Real.rpow_add hr.1]; congr 2; ring
          have hnn_rad : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
              fun r : ℝ => g_V r * r ^ (-D) * r ^ (J - 1) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact mul_nonneg (mul_nonneg (hg_B r).1 (Real.rpow_nonneg hr.1.le _))
              (Real.rpow_nonneg hr.1.le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_rad hnn_rad, hpair_g]
        have hrest_ge : ENNReal.ofReal ((1 / (2 * (n : ℝ) + 1)) ^ n) ≤
            ∏ m ∈ Finset.univ.erase m_top, ∫⁻ t in Ioo (0 : ℝ) 1, q_1d m t := by
          have hpow_le : (1 / (2 * (n : ℝ) + 1)) ^ n ≤
              (1 / (2 * (n : ℝ) + 1)) ^ (Finset.univ.erase m_top).card :=
            pow_le_pow_of_le_one (by positivity)
              (one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq one_div_one)
              (Finset.card_erase_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
          refine (ENNReal.ofReal_le_ofReal hpow_le).trans ?_
          rw [ENNReal.ofReal_pow (by positivity), ← Finset.prod_const]
          refine Finset.prod_le_prod' fun m hm => ?_
          have hne : m ≠ m_top := Finset.ne_of_mem_erase hm
          simp only [q_1d, hne, ↓reduceIte]
          by_cases hgt : j0 < m
          · simp only [hgt, ↓reduceIte]
            have h1 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (2 * m.1)) =
                ENNReal.ofReal (1 / (2 * (m.1 : ℝ) + 1)) := by
              have hc : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (2 * m.1)) =
                  ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ ((2 * m.1 : ℕ) : ℝ)) :=
                setLIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [Real.rpow_natCast]
              rw [hc, (lintegral_Ioo_zero_one_rpow (α := ((2 * m.1 : ℕ) : ℝ))).1
                (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m.1)])]
              congr 1; push_cast; rfl
            rw [h1]
            apply ENNReal.ofReal_le_ofReal
            have hm_le_n : (m.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast m.2.le
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          · simp only [hgt, ↓reduceIte, ENNReal.ofReal_one]
            simp only [lintegral_one, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
              Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_one.mpr
              (one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq one_div_one)
        rw [htop_int]
        have hv_nn : 0 ≤ ((1 + V) ^ (1 - α) - 1) / (1 - α) :=
          div_nonneg (by linarith [Real.one_le_rpow (by linarith : 1 ≤ 1 + V) (by linarith : 0 ≤ 1 - α)])
            (by linarith)
        calc
          ENNReal.ofReal (c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)))
              = (ENNReal.ofReal (κ j0 * c_norm) *
                  (ENNReal.ofReal (((1 + V) ^ (1 - α) - 1) / (1 - α)) *
                    ENNReal.ofReal ((1 / (2 * (n : ℝ) + 1)) ^ n))) *
                ENNReal.ofReal ((2 * Real.pi) ^ n) := by
                dsimp [c_rad_rest]
                have hkc_nn : 0 ≤ κ j0 * c_norm := mul_nonneg (hκ j0).le hc_pos.le
                rw [← ENNReal.ofReal_mul hv_nn, ← ENNReal.ofReal_mul hkc_nn,
                  ← ENNReal.ofReal_mul (mul_nonneg hkc_nn (mul_nonneg hv_nn (by positivity)))]
                congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest_ge zero_le) zero_le)
                zero_le
      simp_rw [hpt_in]
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg hgrin_nn)]
      have hl_eq := (ofReal_integral_eq_lintegral_ofReal hgrin_int
        (Filter.Eventually.of_forall hgrin_nn)).symm
      rw [hl_eq] at hl_ge
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgrin_nn)).mp hl_ge
    exact ⟨hfV_bm, hmod_le_C, hinner_ge⟩
  exact @horl_props

private theorem iteratedRankOnePMin_div_below_part {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ)
    {c_norm : ℝ} (hc_pos : 0 < c_norm)
    (hphi_meas : Measurable (phiMinIterated n κ))
    {c_phi_lo : ℝ} (hcphi_pos : 0 < c_phi_lo)
    {m_sub : ℝ} (hmsub_pos : 0 < m_sub)
    (hsub_meas : ENNReal.ofReal m_sub ≤
      iteratedHartogsMeasure n κ {z : Fin n → ℂ | c_phi_lo ≤ ‖phiMinIterated n κ z‖})
    {C_orl : ℝ} (hCorl_pos : 0 < C_orl)
    (horl_props : ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ iteratedBetaCrit n →
      let μ := iteratedHartogsMeasure n κ
      let J : ℝ := 2 * (n : ℝ) - 1
      let D : ℝ := (n : ℝ) - 1
      let α : ℝ := ((J - D) / J + 1) / 2
      let c_rad_rest : ℝ := (2 * Real.pi) ^ n * κ ⟨0, by omega⟩ * ((1 / (2 * (n : ℝ) + 1)) ^ n)
      IsBoundedMeas (iteratedOrliczWitness n V) ∧
      (∫⁻ z, ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
          (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl ∧
      c_rad_rest * c_norm * (((1 + V) ^ (1 - α) - 1) / (1 - α)) ≤
        ‖∫ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) ∂μ‖) :
    let μ := iteratedHartogsMeasure n κ
    (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M <
          ENNReal.ofReal t * μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖} ∧
        ENNReal.ofReal M <
          ENNReal.ofReal (t ^ iteratedPMinus n) *
            μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖}) ∧
      ENNReal.ofReal M < eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V)) 1 μ ∧
      ENNReal.ofReal M <
        eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V))
          (ENNReal.ofReal (iteratedPMinus n)) μ) ∧
    (∀ {p M : ℝ}, 1 ≤ p → p ≤ iteratedPMinus n → 0 ≤ M →
      ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
          eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ) := by
  intro μ
  obtain ⟨⟨hp_m_gt1, _, _⟩, _, _, _, _, _⟩ := iteratedHartogs_exponents_and_naive_refutation.1 hn
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set J : ℝ := 2 * (n : ℝ) - 1
  set D : ℝ := (n : ℝ) - 1
  set α : ℝ := ((J - D) / J + 1) / 2
  have hJ_pos : 0 < J := by dsimp [J]; linarith
  have hα_hi : α < 1 := by
    dsimp [α]; have : (J - D) / J < 1 := div_lt_one hJ_pos |>.mpr (by dsimp [J, D]; linarith); linarith
  set c_rad_rest : ℝ := (2 * Real.pi) ^ n * κ ⟨0, by omega⟩ * ((1 / (2 * (n : ℝ) + 1)) ^ n)
  have hcrad_pos : 0 < c_rad_rest := by
    have hκ0 : 0 < κ ⟨0, by omega⟩ := hκ _
    dsimp [c_rad_rest]; positivity
  set m_univ : ℝ := max 1 (μ Set.univ).toReal
  have hmuniv_pos : 0 < m_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Simultaneous divergence of `iteratedRankOnePMin n κ (iteratedOrliczWitness n V)` as `V → +∞`:
  have hDivWitness : ∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M <
          ENNReal.ofReal t * μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖} ∧
        ENNReal.ofReal M <
          ENNReal.ofReal (t ^ iteratedPMinus n) *
            μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖}) ∧
      ENNReal.ofReal M < eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V)) 1 μ ∧
      ENNReal.ofReal M <
        eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V))
          (ENNReal.ofReal (iteratedPMinus n)) μ := by
    intro M hM
    have hm_pm_pos : 0 < m_sub ^ (1 / iteratedPMinus n) := Real.rpow_pos_of_pos hmsub_pos _
    set t_tar : ℝ := max 1 (max ((M + 1) / m_sub + 1) ((M + 1) / m_sub ^ (1 / iteratedPMinus n) + 1))
    have ht_ge1 : 1 ≤ t_tar := le_max_left _ _
    have ht_pos : 0 < t_tar := zero_lt_one.trans_le ht_ge1
    set K_req : ℝ := (2 * t_tar / c_phi_lo) / (c_rad_rest * c_norm)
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
      (by unfold iteratedBetaCrit; exact div_nonneg (by linarith) (by linarith))
    set Sf_V := iteratedRankOnePMin n κ (iteratedOrliczWitness n V)
    set c_V : ℝ := ‖∫ z, iteratedOrliczWitness n V z * star (phiMinIterated n κ z) ∂μ‖
    have hcV_gt : 2 * t_tar < c_V * c_phi_lo := by
      have hWV : W < (1 + V) ^ (1 - α) := by
        calc
          W = (W ^ (1 / (1 - α))) ^ (1 - α) := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h1a_pos.ne', Real.rpow_one]
          _ < (1 + V) ^ (1 - α) := Real.rpow_lt_rpow (by positivity) (by dsimp [V]; linarith) h1a_pos
      have hquot_gt : K_req < ((1 + V) ^ (1 - α) - 1) / (1 - α) := by
        rw [lt_div_iff₀ h1a_pos]; dsimp [W] at hWV; linarith
      have hmul1 := mul_lt_mul_of_pos_left hquot_gt (by positivity : 0 < c_rad_rest * c_norm)
      have heq1 : c_rad_rest * c_norm * K_req = 2 * t_tar / c_phi_lo := by
        dsimp [K_req]; field_simp [hcrad_pos.ne', hc_pos.ne']
      rw [heq1] at hmul1
      have hcV_ge : 2 * t_tar / c_phi_lo < c_V := hmul1.trans_le hinner_V
      rwa [div_lt_iff₀ hcphi_pos] at hcV_ge
    have hmeas_ge : ENNReal.ofReal m_sub ≤ μ {z | t_tar < ‖Sf_V z‖} := by
      refine hsub_meas.trans (measure_mono fun z hz => ?_)
      change c_phi_lo ≤ ‖phiMinIterated n κ z‖ at hz
      change t_tar < ‖(∫ w, iteratedOrliczWitness n V w * star (phiMinIterated n κ w) ∂μ) *
        phiMinIterated n κ z‖
      rw [norm_mul]
      calc
        t_tar < 2 * t_tar := by linarith
        _ < c_V * c_phi_lo := hcV_gt
        _ ≤ c_V * ‖phiMinIterated n κ z‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have ht_m1 : M < t_tar * m_sub := by
      have hge : (M + 1) / m_sub + 1 ≤ t_tar := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_right hge hmsub_pos.le
      have he : ((M + 1) / m_sub + 1) * m_sub = M + 1 + m_sub := by field_simp [hmsub_pos.ne']
      linarith
    have ht_m2 : M < t_tar * m_sub ^ (1 / iteratedPMinus n) := by
      have hge : (M + 1) / m_sub ^ (1 / iteratedPMinus n) + 1 ≤ t_tar :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hm := mul_le_mul_of_nonneg_right hge hm_pm_pos.le
      have he : ((M + 1) / m_sub ^ (1 / iteratedPMinus n) + 1) * m_sub ^ (1 / iteratedPMinus n) =
          M + 1 + m_sub ^ (1 / iteratedPMinus n) := by field_simp [hm_pm_pos.ne']
      linarith
    have hSf_meas : Measurable Sf_V := measurable_const.mul hphi_meas
    have hS_t : MeasurableSet {z : Fin n → ℂ | t_tar < ‖Sf_V z‖} :=
      measurableSet_lt measurable_const hSf_meas.norm
    refine ⟨⟨t_tar, ht_pos, ?_, ?_⟩, ?_, ?_⟩
    · calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_sub) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1
        _ = ENNReal.ofReal t_tar * ENNReal.ofReal m_sub := ENNReal.ofReal_mul ht_pos.le
        _ ≤ ENNReal.ofReal t_tar * μ {z | t_tar < ‖Sf_V z‖} :=
          mul_le_mul_of_nonneg_left hmeas_ge zero_le
    · have htrp : t_tar ≤ t_tar ^ iteratedPMinus n := by
        calc
          t_tar = t_tar ^ (1 : ℝ) := (Real.rpow_one t_tar).symm
          _ ≤ t_tar ^ iteratedPMinus n := Real.rpow_le_rpow_of_exponent_le ht_ge1 hp_m_gt1.le
      calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_sub) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m1
        _ ≤ ENNReal.ofReal (t_tar ^ iteratedPMinus n * m_sub) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htrp hmsub_pos.le)
        _ = ENNReal.ofReal (t_tar ^ iteratedPMinus n) * ENNReal.ofReal m_sub :=
          ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (t_tar ^ iteratedPMinus n) * μ {z | t_tar < ‖Sf_V z‖} :=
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
    · have hp_m0 : 0 < iteratedPMinus n := by linarith
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_m0).ne' ENNReal.ofReal_ne_top
        hSf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_m0.le]
      have hle_pm : ENNReal.ofReal (t_tar ^ iteratedPMinus n) * ENNReal.ofReal m_sub ≤
          ∫⁻ z, ‖Sf_V z‖ₑ ^ iteratedPMinus n ∂μ := by
        calc
          ENNReal.ofReal (t_tar ^ iteratedPMinus n) * ENNReal.ofReal m_sub
              ≤ ENNReal.ofReal (t_tar ^ iteratedPMinus n) * μ {z | t_tar < ‖Sf_V z‖} :=
                mul_le_mul_of_nonneg_left hmeas_ge zero_le
          _ = ∫⁻ _z in {z | t_tar < ‖Sf_V z‖}, ENNReal.ofReal (t_tar ^ iteratedPMinus n) ∂μ := by
                simp [mul_comm]
          _ ≤ ∫⁻ z in {z | t_tar < ‖Sf_V z‖}, ‖Sf_V z‖ₑ ^ iteratedPMinus n ∂μ := by
                refine setLIntegral_mono' hS_t fun z hz => ?_
                change t_tar < ‖Sf_V z‖ at hz
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le hz.le hp_m0.le)
          _ ≤ ∫⁻ z, ‖Sf_V z‖ₑ ^ iteratedPMinus n ∂μ := setLIntegral_le_lintegral _ _
      calc
        ENNReal.ofReal M < ENNReal.ofReal (t_tar * m_sub ^ (1 / iteratedPMinus n)) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ht_m2
        _ = (ENNReal.ofReal (t_tar ^ iteratedPMinus n) * ENNReal.ofReal m_sub) ^
              (1 / iteratedPMinus n) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_pos (by positivity),
                Real.mul_rpow (by positivity) hmsub_pos.le,
                ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp_m0.ne', Real.rpow_one]
        _ ≤ (∫⁻ z, ‖Sf_V z‖ₑ ^ iteratedPMinus n ∂μ) ^ (1 / iteratedPMinus n) :=
              ENNReal.rpow_le_rpow hle_pm (by positivity)
  have hUnboundedBelow : ∀ {p M : ℝ}, 1 ≤ p → p ≤ iteratedPMinus n → 0 ≤ M →
      ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
          eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ := by
    intro p M hp1 hp_le hM
    have hp0 : 0 < p := by linarith
    have hp_m0 : 0 < iteratedPMinus n := by linarith
    set B_in : ℝ := C_orl ^ (1 / iteratedPMinus n) * m_univ
    have hBin_pos : 0 < B_in := by dsimp [B_in]; positivity
    set M_big : ℝ := (M * B_in + 1) * m_univ + 1
    obtain ⟨V', hV'1, ⟨t, ht_pos, ht_gt, _⟩, _, _⟩ := hDivWitness M_big (by positivity)
    obtain ⟨hf_bm, hmod_0, _⟩ := horl_props (V := V') (β := 0) hV'1 le_rfl
      (by unfold iteratedBetaCrit; exact div_nonneg (by linarith) (by linarith))
    refine ⟨iteratedOrliczWitness n V', hf_bm, ?_⟩
    have hf_pm_le : ∫⁻ z, ‖iteratedOrliczWitness n V' z‖ₑ ^ iteratedPMinus n ∂μ ≤
        ENNReal.ofReal C_orl := by
      refine (lintegral_congr fun z => ?_).trans_le hmod_0
      rw [Real.rpow_zero, mul_one, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_m0.le]
    have hf_lp_le : eLpNorm (iteratedOrliczWitness n V') (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal B_in := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hf_bm.1.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      rcases lt_or_eq_of_le hp_le with hp_lt | rfl
      · set r_q : ℝ := iteratedPMinus n / p
        have hrq_gt1 : 1 < r_q := by dsimp [r_q]; rw [one_lt_div hp0]; exact hp_lt
        set r_q' : ℝ := r_q / (r_q - 1)
        have hpq_r : r_q.HolderConjugate r_q' := by
          rw [Real.holderConjugate_iff]
          refine ⟨hrq_gt1, ?_⟩
          dsimp [r_q']; field_simp [(show r_q ≠ 0 by positivity), (show r_q - 1 ≠ 0 by linarith)]; ring
        have hcs : ∫⁻ z, ‖iteratedOrliczWitness n V' z‖ₑ ^ p ∂μ ≤
            (ENNReal.ofReal C_orl) ^ (1 / r_q) * (ENNReal.ofReal m_univ) ^ (1 / r_q') := by
          calc
            ∫⁻ z, ‖iteratedOrliczWitness n V' z‖ₑ ^ p ∂μ
                = ∫⁻ z, (‖iteratedOrliczWitness n V' z‖ₑ ^ p) * 1 ∂μ := by simp
            _ ≤ (∫⁻ z, (‖iteratedOrliczWitness n V' z‖ₑ ^ p) ^ r_q ∂μ) ^ (1 / r_q) *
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
          (∫⁻ z, ‖iteratedOrliczWitness n V' z‖ₑ ^ p ∂μ) ^ (1 / p)
              ≤ ((ENNReal.ofReal C_orl) ^ (1 / r_q) *
                  (ENNReal.ofReal m_univ) ^ (1 / r_q')) ^ (1 / p) :=
                ENNReal.rpow_le_rpow hcs (by positivity)
          _ ≤ ENNReal.ofReal B_in := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                  ENNReal.ofReal_rpow_of_pos hCorl_pos, ENNReal.ofReal_rpow_of_pos hmuniv_pos,
                  ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have he1 : 1 / r_q * (1 / p) = 1 / iteratedPMinus n := by
                  dsimp [r_q]; field_simp [hp0.ne', hp_m0.ne']
                have he2 : 1 / r_q' * (1 / p) ≤ 1 := by
                  have h1 : 1 / r_q' ≤ 1 := by
                    dsimp [r_q']; rw [one_div_div]
                    exact div_le_one (by linarith) |>.mpr (by linarith)
                  have h2 : 1 / p ≤ 1 := div_le_one hp0 |>.mpr hp1
                  exact mul_le_one₀ h1 (by positivity) h2
                rw [he1]; dsimp [B_in]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc
                  m_univ ^ (1 / r_q' * (1 / p)) ≤ m_univ ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he2
                  _ = m_univ := Real.rpow_one _
      · calc
          (∫⁻ z, ‖iteratedOrliczWitness n V' z‖ₑ ^ iteratedPMinus n ∂μ) ^ (1 / iteratedPMinus n)
              ≤ (ENNReal.ofReal C_orl) ^ (1 / iteratedPMinus n) :=
                ENNReal.rpow_le_rpow hf_pm_le (by positivity)
          _ = ENNReal.ofReal (C_orl ^ (1 / iteratedPMinus n)) := ENNReal.ofReal_rpow_of_pos hCorl_pos
          _ ≤ ENNReal.ofReal B_in := by
                apply ENNReal.ofReal_le_ofReal; dsimp [B_in]
                calc
                  C_orl ^ (1 / iteratedPMinus n) = C_orl ^ (1 / iteratedPMinus n) * 1 := (mul_one _).symm
                  _ ≤ C_orl ^ (1 / iteratedPMinus n) * m_univ :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    set Sf := iteratedRankOnePMin n κ (iteratedOrliczWitness n V')
    have hSf_meas : Measurable Sf := measurable_const.mul hphi_meas
    set A_t := {z : Fin n → ℂ | t < ‖Sf z‖}
    have hAt_meas : MeasurableSet A_t := measurableSet_lt measurable_const hSf_meas.norm
    have hAt_le_univ : μ A_t ≤ ENNReal.ofReal m_univ := by
      calc
        μ A_t ≤ μ Set.univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal (μ Set.univ).toReal := (ENNReal.ofReal_toReal (measure_lt_top μ _).ne).symm
        _ ≤ ENNReal.ofReal m_univ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hSf_ge : ENNReal.ofReal (M * B_in + 1) ≤ eLpNorm Sf (ENNReal.ofReal p) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top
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
      ENNReal.ofReal M * eLpNorm (iteratedOrliczWitness n V') (ENNReal.ofReal p) μ
          ≤ ENNReal.ofReal M * ENNReal.ofReal B_in := mul_le_mul_of_nonneg_left hf_lp_le zero_le
      _ = ENNReal.ofReal (M * B_in) := (ENNReal.ofReal_mul hM).symm
      _ < ENNReal.ofReal (M * B_in + 1) :=
            ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
      _ ≤ eLpNorm Sf (ENNReal.ofReal p) μ := hSf_ge
  exact ⟨hDivWitness, hUnboundedBelow⟩

/-- **Theorem 3.1(2)–(3) — Unconditional Two-Sided Endpoint Blow-Up, Outside-Range Divergence,
Weak-`(p_-(n), p_-(n))` Failure, and Critical Orlicz `β_crit(n) = (n - 1)/n` Counterexample:**
Valid for ALL `n ≥ 2` and ALL positive face weights `κ : Fin n → ℝ` (in particular both `κ ≡ 1`
and exact Euclidean `(2n - 1)`-dimensional Hausdorff hypersurface measure `κ = (√2, ..., √2, 1)`). -/
theorem iteratedRankOnePMin_unconditional_endpoints {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ) :
    let μ := iteratedHartogsMeasure n κ
    (∫⁻ z, ‖phiMinIterated n κ z‖ₑ ^ (2 : ℝ) ∂μ = 1 ∧
      (∀ f g, IsBoundedMeas f → IsBoundedMeas g →
        ∫ z, iteratedRankOnePMin n κ f z * star (g z) ∂μ =
          ∫ z, f z * star (iteratedRankOnePMin n κ g z) ∂μ) ∧
      (∀ f, IsBoundedMeas f →
        ∫⁻ z, ‖iteratedRankOnePMin n κ f z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < iteratedPPlus n →
      ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) μ ∧
        ENNReal.ofReal (c_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, iteratedPMinus n < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBoundedMeas f →
        eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ) →
      c_minus * (p - iteratedPMinus n) ^ (-iteratedBlowupExp n) ≤ M) ∧
    (∀ {p : ℝ}, iteratedPPlus n ≤ p →
      IsBoundedMeas (iteratedTopWitness n) ∧
        eLpNorm (iteratedRankOnePMin n κ (iteratedTopWitness n)) (ENNReal.ofReal p) μ = ⊤) ∧
    ((∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ iteratedBetaCrit n →
        IsBoundedMeas (iteratedOrliczWitness n V) ∧
        (∫⁻ z, ENNReal.ofReal (‖iteratedOrliczWitness n V z‖ ^ iteratedPMinus n *
            (1 + Real.posLog ‖iteratedOrliczWitness n V z‖) ^ β) ∂μ) ≤ ENNReal.ofReal C_orl) ∧
      (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
        (∃ t > (0 : ℝ),
          ENNReal.ofReal M <
            ENNReal.ofReal t * μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖} ∧
          ENNReal.ofReal M <
            ENNReal.ofReal (t ^ iteratedPMinus n) *
              μ {z | t < ‖iteratedRankOnePMin n κ (iteratedOrliczWitness n V) z‖}) ∧
        ENNReal.ofReal M < eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V)) 1 μ ∧
        ENNReal.ofReal M <
          eLpNorm (iteratedRankOnePMin n κ (iteratedOrliczWitness n V))
            (ENNReal.ofReal (iteratedPMinus n)) μ) ∧
      (∀ {p M : ℝ}, 1 ≤ p → p ≤ iteratedPMinus n → 0 ≤ M →
        ∃ f : (Fin n → ℂ) → ℂ, IsBoundedMeas f ∧
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ <
            eLpNorm (iteratedRankOnePMin n κ f) (ENNReal.ofReal p) μ)) := by
  intro μ
  obtain ⟨hc1, hc2, hc3, hc4,
      ⟨c_norm, hc_pos, hphi_meas, hphi_def, hbm_int_pair,
        ⟨c_phi_lo, hcphi_pos, m_sub, hmsub_pos, hsub_meas⟩⟩⟩ :=
    iteratedRankOnePMin_blowup_part hn hκ
  obtain ⟨C_orl, hCorl_pos, horl_props⟩ :=
    iteratedRankOnePMin_orlicz_props_part hn hκ hc_pos hphi_def hbm_int_pair
  obtain ⟨hDivWitness, hUnboundedBelow⟩ :=
    iteratedRankOnePMin_div_below_part hn hκ hc_pos hphi_meas hcphi_pos hmsub_pos
      hsub_meas hCorl_pos horl_props
  exact ⟨hc1, hc2, hc3, hc4,
    ⟨⟨C_orl, hCorl_pos, fun hV hβ0 hβ_hi => ⟨(horl_props hV hβ0 hβ_hi).1, (horl_props hV hβ0 hβ_hi).2.1⟩⟩,
      hDivWitness, hUnboundedBelow⟩⟩

/-- **Conditional Upper Synthesis on `bℍ_n` (from `L²` Contractivity + Weak-Type `(p_+(n), p_+(n))`):**
Applies to ANY self-adjoint operator `S` on `(bℍ_n, μ)` (`for both κ ≡ 1 and Euclidean κ = (√2, ..., √2, 1)`)
satisfying `L²` contractivity and weak-type `(p_+(n), p_+(n))`, proving matching two-sided
`(p_+(n) - p)^{-(n-1)/(2n-1)}` and `(p - p_-(n))^{-(n-1)/(2n-1)}` upper bounds, Lorentz
`L^{p_-(n), 1}(μ) → L^{p_-(n)}(μ)` boundedness, and Zygmund–Orlicz characterization
`β > iteratedBetaCrit n = (n - 1) / n`. -/
theorem iteratedHartogs_upper_bounds_of_weakType {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Fin n → ℂ)) [IsFiniteMeasure μ]
    (S : ((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ))
    (hS_meas : ∀ f, IsBoundedMeas f → Measurable (S f))
    (hS_sub : ∀ f, IsBoundedMeas f → ∀ t > (0 : ℝ), ∀ᵐ z ∂μ,
      ‖S f z‖ ≤ ‖S ({w | t < ‖f w‖}.indicator f) z‖ + ‖S ({w | ‖f w‖ ≤ t}.indicator f) z‖)
    (hS_symm : ∀ f g, IsBoundedMeas f → IsBoundedMeas g →
      ∫ z, S f z * star (g z) ∂μ = ∫ z, f z * star (S g z) ∂μ)
    (hL2 : ∀ g, IsBoundedMeas g →
      ∫⁻ z, ‖S g z‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂μ)
    {C_n : ℝ} (hC : 0 ≤ C_n)
    (hweak : ∀ g, IsBoundedMeas g → ∀ t > (0 : ℝ),
      μ {z | t < ‖S g z‖} ≤
        ENNReal.ofReal (C_n / t ^ iteratedPPlus n) * ∫⁻ z, ‖g z‖ₑ ^ iteratedPPlus n ∂μ) :
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < iteratedPPlus n → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_plus * (iteratedPPlus n - p) ^ (-iteratedBlowupExp n)) *
          eLpNorm f (ENNReal.ofReal p) μ) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, iteratedPMinus n < p → p ≤ 2 → ∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (K_minus * (p - iteratedPMinus n) ^ (-iteratedBlowupExp n)) *
          eLpNorm f (ENNReal.ofReal p) μ) ∧
    (∀ f, IsBoundedMeas f →
      eLpNorm (S f) (ENNReal.ofReal (iteratedPMinus n)) μ ≤
        ENNReal.ofReal (C_n ^ iteratedBlowupExp n) *
          (ENNReal.ofReal (iteratedPMinus n) *
            ∫⁻ lam in Ioi (0 : ℝ),
              (μ {z | lam < ‖f z‖}) ^ ((n : ℝ) / (2 * (n : ℝ) - 1)))) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(iteratedPPlus n - 1))) (Ioi (0 : ℝ)) ↔
      iteratedBetaCrit n < β) := by
  obtain ⟨⟨_, _, hp_p_gt2⟩, hp_m_conj, hinv_pp, ⟨_, hbeta_pp⟩, _, _⟩ :=
    iteratedHartogs_exponents_and_naive_refutation.1 hn
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hneg_inv : -1 / iteratedPPlus n = -iteratedBlowupExp n := by
    rw [← hinv_pp]; ring
  have hlor_exp : (iteratedPPlus n - 1) / iteratedPPlus n =
      (n : ℝ) / (2 * (n : ℝ) - 1) := by
    unfold iteratedPPlus; field_simp [hnm1_pos.ne', h2n1_pos.ne']; ring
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
      _ ≤ (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ Set.univ) ^ (1 / (2 : ℝ)) := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow (hL2 f hf) (by positivity))
            (ENNReal.rpow_le_rpow ?_ (by positivity))
          simp
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf.lintegral_rpow_lt_top μ (by norm_num)).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top μ Set.univ).ne)
  have hlor := lorentz_duality_bound_of_weakType μ S hS_map hS_symm (by linarith : 1 < iteratedPPlus n)
    hC hweak
  refine ⟨⟨K_plus, hKp, fun hp2 hpp f hf => by simpa [hneg_inv] using hup hp2 hpp f hf⟩,
    ⟨K_minus, hKm, fun hpm hp2 f hf => ?_⟩,
    fun f hf => ?_,
    fun {β} => ?_⟩
  · rw [hp_m_conj] at hpm
    have h := hlo hpm hp2 f hf
    rwa [← hp_m_conj, hneg_inv] at h
  · have h := hlor f hf
    rwa [← hp_m_conj, hinv_pp, hlor_exp] at h
  · rw [zygmund_orlicz_integrable_iff (by linarith : 1 < iteratedPPlus n), hbeta_pp]

end HartogsSzegoParity
