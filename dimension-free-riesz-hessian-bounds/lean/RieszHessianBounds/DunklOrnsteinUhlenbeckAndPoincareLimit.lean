/-
# Dunkl-Schrödinger Obstacle Halving, Gaussian Variance-Scaling Dictionary, and Poincaré-Mehler Spherical Limit

This module formalizes:
1. Direct Beurling-Deny sub-Markovian obstacle halving for Dunkl-Schrödinger Riesz transforms `R_{k, V}`,
   establishing weak-`(1, 1)` bounds `≤ M_k + 2` (real) and `≤ (4 / π)(M_k + 2)` (complex), and `≤ 2` / `≤ 8 / π`
   when `M_k = 0` (`W`-invariant data or Euclidean `-Δ + V`, `V ≥ 0`; cf. Mukherjee, `arXiv:2609.08492v1`, 2026).
2. Gaussian Ornstein-Uhlenbeck variance-scaling dictionary (`≤ 2` vs `≤ 4`), Hermite chaos identities,
   Epperson's `p = 1` holomorphy sector collapse, and complex-time Mehler super-Gaussian `L¹(γ_n)` blowup.
3. Scalar Poincaré-Mehler heat eigenvalue/multiplier limits on `S^{n-1}(√n)` (matching the classical
   radial harmonic multiplier `r^k` at `r = e^{-t}`),
   abstract normed-space chaos-approximation lemma, Gauss-Weingarten shape-operator `O(1/n)` decay,
   and an arithmetic `n ≥ 16` comparison for the `k = 1` ball-Riesz multiplier of Arcozzi
   (`Ark. Mat.` 36 (1998), eq. (36), p. 214).
-/
import RieszHessianBounds.ObstacleWeakOneOne
import RieszHessianBounds.ComplexEightOverPi
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal RealInnerProductSpace

namespace RieszHessianBounds

/-!
## 1. Dunkl–Schrödinger Sub-Markovian Obstacle Halving `≤ M_k + 2` & Complex `(4 / π) * (M_k + 2)`
(`the accompanying exposition Proposition 3.1`, eq. `(3.1)` & `verification note accompanying exposition` §2.3)
-/

/-- Predicate for a `1`-Lipschitz normal contraction `Φ : ℝ → ℝ` (`Φ 0 = 0` and
`|Φ a - Φ b| ≤ |a - b|` for all `a, b ∈ ℝ`) in the Beurling–Deny Dirichlet-form criterion. -/
def IsNormalContraction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ∀ a b : ℝ, |Φ a - Φ b| ≤ |a - b|

/-- Any `1`-Lipschitz normal contraction shrinks absolute values: `|Φ a| ≤ |a|`. -/
theorem IsNormalContraction.abs_le {Φ : ℝ → ℝ} (hΦ : IsNormalContraction Φ) (a : ℝ) :
    |Φ a| ≤ |a| := by
  have h := hΦ.2 a 0
  simpa [hΦ.1] using h

/-- **Beurling–Deny Reflection Jump-Difference Contraction (`the accompanying exposition` Proposition 3.1, line 126):**
for any `1`-Lipschitz map `Φ : ℝ → ℝ` and any group/monoid action element `g : G` on `X`,
`|Φ (u x) - Φ (u (g • x))| ^ 2 ≤ |u x - u (g • x)| ^ 2`. -/
theorem normalContraction_reflection_diff_sq_le {G X : Type*} [SMul G X]
    {Φ : ℝ → ℝ} (hΦ_lip : ∀ a b : ℝ, |Φ a - Φ b| ≤ |a - b|)
    (u : X → ℝ) (g : G) (x : X) :
    |Φ (u x) - Φ (u (g • x))| ^ 2 ≤ |u x - u (g • x)| ^ 2 := by
  have h := hΦ_lip (u x) (u (g • x))
  nlinarith [abs_nonneg (Φ (u x) - Φ (u (g • x))), abs_nonneg (u x - u (g • x))]

/-- **Beurling–Deny Nonnegative Schrödinger Potential Contraction (`the accompanying exposition` Proposition 3.1,
line 126):** for any `1`-Lipschitz normal contraction `Φ : ℝ → ℝ` (`Φ 0 = 0`) and nonnegative
potential value `0 ≤ V x`, `V x * |Φ (u x)| ^ 2 ≤ V x * |u x| ^ 2`. -/
theorem normalContraction_potential_sq_le {X : Type*}
    {Φ : ℝ → ℝ} (hΦ : IsNormalContraction Φ)
    {V : X → ℝ} (u : X → ℝ) {x : X} (hV : 0 ≤ V x) :
    V x * |Φ (u x)| ^ 2 ≤ V x * |u x| ^ 2 := by
  have habs : |Φ (u x)| ≤ |u x| := hΦ.abs_le (u x)
  have hsq : |Φ (u x)| ^ 2 ≤ |u x| ^ 2 := by
    nlinarith [abs_nonneg (Φ (u x)), abs_nonneg (u x)]
  exact mul_le_mul_of_nonneg_left hsq hV

/-- Combined pointwise Dunkl–Schrödinger jump-plus-potential contraction under any `1`-Lipschitz
normal contraction `Φ : ℝ → ℝ` (`Φ 0 = 0`), finite reflection set `s : Finset G` with nonnegative
weights `0 ≤ w g`, and nonnegative potential `0 ≤ V x`. -/
theorem normalContraction_dunkl_schrodinger_pointwise {G X : Type*} [SMul G X]
    {Φ : ℝ → ℝ} (hΦ : IsNormalContraction Φ)
    (s : Finset G) {w : G → ℝ} (hw : ∀ g ∈ s, 0 ≤ w g)
    {V : X → ℝ} (u : X → ℝ) {x : X} (hV : 0 ≤ V x) :
    (∑ g ∈ s, w g * |Φ (u x) - Φ (u (g • x))| ^ 2) + V x * |Φ (u x)| ^ 2 ≤
      (∑ g ∈ s, w g * |u x - u (g • x)| ^ 2) + V x * |u x| ^ 2 := by
  refine add_le_add ?_ (normalContraction_potential_sq_le hΦ u hV)
  refine Finset.sum_le_sum fun g hg => ?_
  exact mul_le_mul_of_nonneg_left (normalContraction_reflection_diff_sq_le hΦ.2 u g x) (hw g hg)

/-- Upper truncation `r ↦ min r lam` is `1`-Lipschitz on `ℝ` for every `lam : ℝ`. -/
theorem abs_min_sub_min_le (a b lam : ℝ) :
    |min a lam - min b lam| ≤ |a - b| := by
  rcases le_total a lam with ha | ha <;> rcases le_total b lam with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb]
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
      by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb]
    exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
      by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
  · simp [min_eq_right ha, min_eq_right hb]

/-- Symmetric two-sided clamping `r ↦ max (-lam) (min r lam)` (`0 ≤ lam`) is a `1`-Lipschitz
normal contraction (`Φ 0 = 0`). -/
theorem isNormalContraction_clamp {lam : ℝ} (hlam : 0 ≤ lam) :
    IsNormalContraction (fun r => max (-lam) (min r lam)) := by
  refine ⟨by simp [min_eq_left hlam, max_eq_right (neg_nonpos.mpr hlam)], fun a b => ?_⟩
  set x := min a lam
  set y := min b lam
  have hxy : |x - y| ≤ |a - b| := abs_min_sub_min_le a b lam
  have hmax : |max (-lam) x - max (-lam) y| ≤ |x - y| := by
    rcases le_total (-lam) x with hx | hx <;> rcases le_total (-lam) y with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_abs_le (x - y)],
        by linarith [le_abs_self (x - y), neg_abs_le (x - y)]⟩
    · rw [max_eq_left hx, max_eq_right hy]
      exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_abs_le (x - y)],
        by linarith [le_abs_self (x - y), neg_abs_le (x - y)]⟩
    · simp [max_eq_left hx, max_eq_left hy]
  exact hmax.trans hxy

/-- **Concrete 1D `ℤ₂` Dunkl Jump-Difference Truncation Decrease (`verification note accompanying exposition` §2.3,
line 90):** for every `u : ℝ → ℝ`, `lam : ℝ`, and `x : ℝ`,
`|(min (u x) lam) - (min (u (-x)) lam)| ^ 2 ≤ |u x - u (-x)| ^ 2`. -/
theorem z2_dunkl_jump_diff_trunc_sq_le (u : ℝ → ℝ) (lam x : ℝ) :
    |(min (u x) lam) - (min (u (-x)) lam)| ^ 2 ≤ |u x - u (-x)| ^ 2 := by
  have h := abs_min_sub_min_le (u x) (u (-x)) lam
  nlinarith [abs_nonneg (min (u x) lam - min (u (-x)) lam), abs_nonneg (u x - u (-x))]

/-- Weighted 1D `ℤ₂` Dunkl singular jump integrand decrease under upper truncation `min(u, lam)`
(`verification note accompanying exposition` §2.3, line 90:
`((u(x) - u(-x)) / x)² |x|^{2k}` decreases pointwise for every `x : ℝ` and `k : ℝ`). -/
theorem z2_dunkl_weighted_jump_integrand_trunc_le (u : ℝ → ℝ) (lam k x : ℝ) :
    ((min (u x) lam - min (u (-x)) lam) / x) ^ 2 * |x| ^ (2 * k) ≤
      ((u x - u (-x)) / x) ^ 2 * |x| ^ (2 * k) := by
  have hjump := z2_dunkl_jump_diff_trunc_sq_le u lam x
  rw [sq_abs, sq_abs] at hjump
  have hdiv : ((min (u x) lam - min (u (-x)) lam) / x) ^ 2 ≤ ((u x - u (-x)) / x) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right hjump (sq_nonneg x)
  exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg (abs_nonneg x) _)

/-- Any finite reflection-jump energy functional is `IsSubMarkovianQuadratic` (`Defs.lean`). -/
theorem isSubMarkovianQuadratic_finite_reflection_jump {G X : Type*} [SMul G X]
    (pts : Finset X) (s : Finset G) {w : G → ℝ} (hw : ∀ g ∈ s, 0 ≤ w g) :
    IsSubMarkovianQuadratic
      (fun u : X → ℝ => ∑ x ∈ pts, ∑ g ∈ s, w g * |u x - u (g • x)| ^ 2) := by
  refine ⟨fun u => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun g hg =>
    mul_nonneg (hw g hg) (sq_nonneg _), fun u lam _ => ?_⟩
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun g hg => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw g hg)
  have h := abs_min_sub_min_le (u x) (u (g • x)) lam
  nlinarith [abs_nonneg (min (u x) lam - min (u (g • x)) lam), abs_nonneg (u x - u (g • x))]

/-- **Reflected Contact-Set Measure Bound (`Mukherjee 2026` eqs. `(1.10)`–`(1.11)` &
`the accompanying exposition` §3.1, line 114):**
if `A : Finset ι` indexes `M_k = A.card` active root reflections `σ α : X → X` satisfying
`ν_k (σ α '' Ω) ≤ ν_k Ω`, then the reflected contact set `Ω^♯ = Ω ∪ ⋃ α ∈ A, σ α '' Ω` obeys
`ν_k Ω^♯ ≤ ENNReal.ofReal ((A.card : ℝ) + 1) * ν_k Ω`, while `G`-invariance (`σ α '' Ω ⊆ Ω`)
collapses `Ω^♯ = Ω` (`M_k = 0`). -/
theorem reflected_contact_set_measure_le {X ι : Type*} [MeasurableSpace X]
    (ν_k : Measure X) (A : Finset ι) (σ : ι → X → X) (Ω : Set X)
    (hσ : ∀ α ∈ A, ν_k (σ α '' Ω) ≤ ν_k Ω) :
    ν_k (Ω ∪ ⋃ α ∈ A, σ α '' Ω) ≤ ENNReal.ofReal ((A.card : ℝ) + 1) * ν_k Ω := by
  have hunion : ν_k (⋃ α ∈ A, σ α '' Ω) ≤ (A.card : ENNReal) * ν_k Ω := by
    calc
      ν_k (⋃ α ∈ A, σ α '' Ω)
        ≤ ∑ α ∈ A, ν_k (σ α '' Ω) := measure_biUnion_finset_le A (fun α => σ α '' Ω)
      _ ≤ ∑ _α ∈ A, ν_k Ω := Finset.sum_le_sum hσ
      _ = (A.card : ENNReal) * ν_k Ω := by simp
  have hcard : ENNReal.ofReal ((A.card : ℝ) + 1) = (A.card : ENNReal) + 1 := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  calc
    ν_k (Ω ∪ ⋃ α ∈ A, σ α '' Ω)
      ≤ ν_k Ω + ν_k (⋃ α ∈ A, σ α '' Ω) := measure_union_le _ _
    _ ≤ 1 * ν_k Ω + (A.card : ENNReal) * ν_k Ω := by
        rw [one_mul]
        exact add_le_add le_rfl hunion
    _ = ENNReal.ofReal ((A.card : ℝ) + 1) * ν_k Ω := by
        rw [hcard, add_mul, add_comm]

/-- On `G`-invariant contact sets (`∀ α ∈ A, σ α '' Ω ⊆ Ω`), the reflected enlargement collapses to
`Ω^♯ = Ω` (`Mukherjee 2026` Theorem 1.2, p. 6; `the accompanying exposition` Proposition 3.1(2)). -/
theorem reflected_contact_set_eq_self_of_invariant {X ι : Type*}
    (A : Finset ι) (σ : ι → X → X) (Ω : Set X)
    (hinv : ∀ α ∈ A, σ α '' Ω ⊆ Ω) :
    Ω ∪ (⋃ α ∈ A, σ α '' Ω) = Ω := by
  refine Set.union_eq_self_of_subset_right ?_
  exact Set.iUnion₂_subset hinv

/-- **Reflected-Orbit Obstacle Weak-`(1, 1)` Bound `≤ M_k + 2` at Fixed Threshold
(`the accompanying exposition Proposition 3.1(1)`, eq. `(3.1)`):**
for real-valued `f ∈ L¹(ν_k; ℝ)`, reflection multiplicity `0 ≤ M_k`, active contact set `Ω` with
`lam * ν_k(Ω) ≤ ‖f‖_{L¹}`, reflected contact set `Ω^♯` with `ν_k(Ω^♯) ≤ (M_k + 1) * ν_k(Ω)`,
clamped signed balayage `μ = μ₊ - μ₋` (`0 ≤ μ₊, μ₋ ≤ lam`, `∫ μ₊ ≤ ∫ f⁺`, `∫ μ₋ ≤ ∫ f⁻`), and an
operator `T` satisfying `T f = T μ` `ν_k`-a.e. off `Ω^♯` with `L²(ν_k)` contraction on `μ`,
one has `ENNReal.ofReal lam * ν_k {x | lam < ‖T f x‖} ≤ ENNReal.ofReal (M_k + 2) * ∫⁻ x, ‖f x‖ₑ ∂ν_k`. -/
theorem dunkl_schrodinger_reflected_weakOneOne_at {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H) {f μp μm : X → ℝ} {Ω Ω_sharp : Set X}
    {M_k lam : ℝ} (hM_k : 0 ≤ M_k) (hlam : 0 < lam)
    (hf : Integrable f ν_k)
    (hμp_int : Integrable μp ν_k) (hμm_int : Integrable μm ν_k)
    (hμp : ∀ᵐ x ∂ν_k, 0 ≤ μp x ∧ μp x ≤ lam)
    (hμm : ∀ᵐ x ∂ν_k, 0 ≤ μm x ∧ μm x ≤ lam)
    (hmass_p : ∫ x, μp x ∂ν_k ≤ ∫ x, max (f x) 0 ∂ν_k)
    (hmass_m : ∫ x, μm x ∂ν_k ≤ ∫ x, max (-f x) 0 ∂ν_k)
    (hΩ : ENNReal.ofReal lam * ν_k Ω ≤ ∫⁻ x, ‖f x‖ₑ ∂ν_k)
    (hΩ_sharp : ν_k Ω_sharp ≤ ENNReal.ofReal (M_k + 1) * ν_k Ω)
    (hloc : ∀ᵐ x ∂ν_k, x ∉ Ω_sharp → T f x = T (fun y => μp y - μm y) x)
    (hT_int : Integrable (fun x => ‖T (fun y => μp y - μm y) x‖ ^ 2) ν_k)
    (hT_L2 : ∫ x, ‖T (fun y => μp y - μm y) x‖ ^ 2 ∂ν_k ≤ ∫ x, (μp x - μm x) ^ 2 ∂ν_k) :
    ENNReal.ofReal lam * ν_k {x | lam < ‖T f x‖} ≤
      ENNReal.ofReal (M_k + 2) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
  have hΩ_sharp_bound :
      ENNReal.ofReal lam * ν_k Ω_sharp ≤
        ENNReal.ofReal (M_k + 1) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
    calc
      ENNReal.ofReal lam * ν_k Ω_sharp
        ≤ ENNReal.ofReal lam * (ENNReal.ofReal (M_k + 1) * ν_k Ω) := by gcongr
      _ = ENNReal.ofReal (M_k + 1) * (ENNReal.ofReal lam * ν_k Ω) := by ring
      _ ≤ ENNReal.ofReal (M_k + 1) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by gcongr
  have hL2 : ∫ x, ‖T (fun y => μp y - μm y) x‖ ^ 2 ∂ν_k ≤ lam * ∫ x, |f x| ∂ν_k :=
    le_trans hT_L2
      (signed_balayage_L2_energy_le ν_k hlam.le hf hμp_int hμm_int hμp hμm hmass_p hmass_m)
  have hcheb : ENNReal.ofReal lam * ν_k {x | lam < ‖T (fun y => μp y - μm y) x‖} ≤
      ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
    calc
      ENNReal.ofReal lam * ν_k {x | lam < ‖T (fun y => μp y - μm y) x‖}
        ≤ ENNReal.ofReal ((lam * ∫ x, |f x| ∂ν_k) / lam) :=
          chebyshev_sq_le_ofReal_div ν_k _ hlam hT_int hL2
      _ = ENNReal.ofReal (∫ x, |f x| ∂ν_k) := by rw [mul_div_cancel_left₀ _ hlam.ne']
      _ = ∫⁻ x, ‖f x‖ₑ ∂ν_k := ofReal_integral_abs_eq_lintegral_enorm ν_k hf
  have hae : ({x | lam < ‖T f x‖} : Set X) ≤ᵐ[ν_k]
      (Ω_sharp ∪ {x | lam < ‖T (fun y => μp y - μm y) x‖}) := by
    filter_upwards [hloc] with x hx hlt
    by_cases hmem : x ∈ Ω_sharp
    · exact Or.inl hmem
    · right
      simpa [hx hmem] using hlt
  have hsplit : ν_k {x | lam < ‖T f x‖} ≤
      ν_k Ω_sharp + ν_k {x | lam < ‖T (fun y => μp y - μm y) x‖} :=
    (measure_mono_ae hae).trans (measure_union_le _ _)
  have hconst : ENNReal.ofReal (M_k + 1) + 1 = ENNReal.ofReal (M_k + 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
    ring_nf
  calc
    ENNReal.ofReal lam * ν_k {x | lam < ‖T f x‖}
      ≤ ENNReal.ofReal lam *
          (ν_k Ω_sharp + ν_k {x | lam < ‖T (fun y => μp y - μm y) x‖}) := by gcongr
    _ = ENNReal.ofReal lam * ν_k Ω_sharp +
          ENNReal.ofReal lam * ν_k {x | lam < ‖T (fun y => μp y - μm y) x‖} := mul_add _ _ _
    _ ≤ ENNReal.ofReal (M_k + 1) * (∫⁻ x, ‖f x‖ₑ ∂ν_k) + 1 * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
        rw [one_mul]
        exact add_le_add hΩ_sharp_bound hcheb
    _ = ENNReal.ofReal (M_k + 2) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
        rw [← add_mul, hconst]

/-- Packaging predicate for reflected-orbit signed partial balayage at height `lam` (`the accompanying exposition`
Proposition 3.1, where `T(f - μ) = ∇_k(u₊ - u₋) = 0` `ν_k`-a.e. off `Ω^♯`). -/
def HasReflectedSignedBalayageAt {X H : Type*} [MeasurableSpace X] (ν_k : Measure X)
    [SeminormedAddCommGroup H] (T : (X → ℝ) → X → H) (f : X → ℝ) (M_k lam : ℝ) : Prop :=
  ∃ (up um μp μm : X → ℝ) (Ω_sharp : Set X),
    Integrable μp ν_k ∧ Integrable μm ν_k ∧
    (∀ᵐ x ∂ν_k, 0 ≤ μp x ∧ μp x ≤ lam) ∧
    (∀ᵐ x ∂ν_k, 0 ≤ μm x ∧ μm x ≤ lam) ∧
    (∫ x, μp x ∂ν_k ≤ ∫ x, max (f x) 0 ∂ν_k) ∧
    (∫ x, μm x ∂ν_k ≤ ∫ x, max (-f x) 0 ∂ν_k) ∧
    (ENNReal.ofReal lam * ν_k {x | 0 < up x} ≤ ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂ν_k) ∧
    (ENNReal.ofReal lam * ν_k {x | 0 < um x} ≤ ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂ν_k) ∧
    (ν_k Ω_sharp ≤ ENNReal.ofReal (M_k + 1) * ν_k ({x | 0 < up x} ∪ {x | 0 < um x})) ∧
    (∀ᵐ x ∂ν_k, x ∉ Ω_sharp → T f x = T (fun y => μp y - μm y) x)

/-- Equivalence for linear operators `T`: vanishing of `T(f - μ)` (`∇_k(u₊ - u₋) = 0`) off `Ω^♯`
is identical to `T f = T μ` off `Ω^♯`. -/
theorem linear_vanishing_off_reflected_iff_eq {X H : Type*} [MeasurableSpace X] (ν_k : Measure X)
    [AddCommGroup H] (T : (X → ℝ) → X → H)
    (hsub : ∀ (g₁ g₂ : X → ℝ) (x : X), T (fun y => g₁ y - g₂ y) x = T g₁ x - T g₂ x)
    (f μ : X → ℝ) (Ω_sharp : Set X) :
    (∀ᵐ x ∂ν_k, x ∉ Ω_sharp → T (fun y => f y - μ y) x = 0) ↔
      (∀ᵐ x ∂ν_k, x ∉ Ω_sharp → T f x = T μ x) := by
  constructor <;> intro h <;> filter_upwards [h] with x hx hmem
  · have h0 := hx hmem
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  · rw [hsub, hx hmem, sub_self]

/-- **Headline Real Dunkl–Schrödinger Weak-`(1, 1)` Bound `≤ M_k + 2` (`the accompanying exposition Proposition 3.1(1)`,
eq. `(3.1)`):**
under `L²(ν_k)` contractivity `∫ ‖T h‖² dν_k ≤ ∫ h² dν_k` and reflected-orbit partial balayage
with `0 ≤ M_k`, `HasWeakOneOneBound ν_k (fun x => ‖T f x‖ₑ) (∫⁻ x, ‖f x‖ₑ ∂ν_k) (M_k + 2)` holds
for every real-valued `f ∈ L¹(ν_k; ℝ)`, halving `2 * (M_k + 2)` in `Mukherjee (2026) Corollary 6.1`. -/
theorem dunkl_schrodinger_real_hasWeakOneOneBound {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H) {f : X → ℝ} (hf : Integrable f ν_k)
    {M_k : ℝ} (hM_k : 0 ≤ M_k)
    (hL2 : ∀ h : X → ℝ, AEStronglyMeasurable h ν_k → Integrable (fun x => (h x) ^ 2) ν_k →
      Integrable (fun x => ‖T h x‖ ^ 2) ν_k ∧
        ∫ x, ‖T h x‖ ^ 2 ∂ν_k ≤ ∫ x, (h x) ^ 2 ∂ν_k)
    (hbal : ∀ lam : ℝ, 0 < lam → HasReflectedSignedBalayageAt ν_k T f M_k lam) :
    HasWeakOneOneBound ν_k (fun x => ‖T f x‖ₑ) (∫⁻ x, ‖f x‖ₑ ∂ν_k) (M_k + 2) := by
  rw [← weakL1_le_iff_hasWeakOneOneBound]
  refine weakL1_enorm_le_of_forall_pos ν_k (T f) (∫⁻ x, ‖f x‖ₑ ∂ν_k) (M_k + 2) (fun lam hlam => ?_)
  obtain ⟨up, um, μp, μm, Ω_sharp, hμp_int, hμm_int, hμp, hμm, hmp, hmm, hap, ham, hΩs, hloc⟩ :=
    hbal lam hlam
  have hΩ : ENNReal.ofReal lam * ν_k ({x | 0 < up x} ∪ {x | 0 < um x}) ≤ ∫⁻ x, ‖f x‖ₑ ∂ν_k :=
    signed_balayage_active_union_le ν_k hf.aemeasurable hap ham
  have hmeas : AEStronglyMeasurable (fun y => μp y - μm y) ν_k :=
    hμp_int.aestronglyMeasurable.sub hμm_int.aestronglyMeasurable
  have hsq_int : Integrable (fun x => (μp x - μm x) ^ 2) ν_k :=
    integrable_sq_signed_balayage hμp_int hμm_int hμp hμm
  obtain ⟨hT_int, hT_L2⟩ := hL2 (fun y => μp y - μm y) hmeas hsq_int
  exact dunkl_schrodinger_reflected_weakOneOne_at ν_k T hM_k hlam hf
    hμp_int hμm_int hμp hμm hmp hmm hΩ hΩs hloc hT_int hT_L2

/-- Explicit halving comparison between `Proposition 3.1`'s direct sub-Markovian bound `M_k + 2`
and `Mukherjee (2026) Corollary 6.1`'s Duhamel perturbation bound `2 * (M_k + 2)`. -/
theorem dunkl_schrodinger_constant_halving {M_k : ℝ} (hM_k : 0 ≤ M_k) :
    M_k + 2 = (2 * (M_k + 2)) / 2 ∧ M_k + 2 < 2 * (M_k + 2) :=
  ⟨by ring, by linarith⟩

/-- **`G`-Invariant & Euclidean Schrödinger Specialization `M_k = 0 ⟹ ≤ 2`
(`the accompanying exposition Proposition 3.1(2)`):**
when `M_k = 0` (covering both `G`-invariant `(V, f)` on Dunkl space and arbitrary `0 ≤ V` for
Euclidean `L_V = -Δ + V`), `dunkl_schrodinger_real_hasWeakOneOneBound` specializes directly to
`HasWeakOneOneBound ν_k (fun x => ‖T f x‖ₑ) (∫⁻ x, ‖f x‖ₑ ∂ν_k) 2`. -/
theorem dunkl_schrodinger_invariant_real_hasWeakOneOneBound_le_two {X H : Type*}
    [MeasurableSpace X] (ν_k : Measure X) [SeminormedAddCommGroup H]
    (T : (X → ℝ) → X → H) {f : X → ℝ} (hf : Integrable f ν_k)
    (hL2 : ∀ h : X → ℝ, AEStronglyMeasurable h ν_k → Integrable (fun x => (h x) ^ 2) ν_k →
      Integrable (fun x => ‖T h x‖ ^ 2) ν_k ∧
        ∫ x, ‖T h x‖ ^ 2 ∂ν_k ≤ ∫ x, (h x) ^ 2 ∂ν_k)
    (hbal : ∀ lam : ℝ, 0 < lam → HasReflectedSignedBalayageAt ν_k T f 0 lam) :
    HasWeakOneOneBound ν_k (fun x => ‖T f x‖ₑ) (∫⁻ x, ‖f x‖ₑ ∂ν_k) 2 := by
  simpa using dunkl_schrodinger_real_hasWeakOneOneBound ν_k T hf le_rfl hL2 hbal

/-- **Pre-Averaged Four-Quadrant Reflected Dunkl–Schrödinger Distribution Bound:**
when `ν_k Ω^♯ ≤ (M_k + 1) * ν_k(Ω₁_pos ∪ Ω₁_neg ∪ Ω₂_pos ∪ Ω₂_neg)` (`0 ≤ M_k`), four-quadrant
clamping and `L²(ν_k)` contractivity yield
`ENNReal.ofReal lam * ν_k {x | lam < N_T f x} ≤ ENNReal.ofReal ((M_k + 2) * S(f))`. -/
theorem dunkl_four_quadrant_pre_averaged_weak_bound {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [SeminormedAddCommGroup H]
    (N_T : (X → ℂ) → X → ℝ) (T : (X → ℝ) → X → H)
    {f : X → ℂ} (hf : Integrable f ν_k) {M_k lam : ℝ} (hM_k : 0 ≤ M_k) (hlam : 0 < lam)
    {μ₁_pos μ₁_neg μ₂_pos μ₂_neg : X → ℝ}
    (hμ₁_pos_int : Integrable μ₁_pos ν_k) (hμ₁_neg_int : Integrable μ₁_neg ν_k)
    (hμ₂_pos_int : Integrable μ₂_pos ν_k) (hμ₂_neg_int : Integrable μ₂_neg ν_k)
    (hμ₁_pos : ∀ x, 0 ≤ μ₁_pos x ∧ μ₁_pos x ≤ lam)
    (hμ₁_neg : ∀ x, 0 ≤ μ₁_neg x ∧ μ₁_neg x ≤ lam)
    (hμ₂_pos : ∀ x, 0 ≤ μ₂_pos x ∧ μ₂_pos x ≤ lam)
    (hμ₂_neg : ∀ x, 0 ≤ μ₂_neg x ∧ μ₂_neg x ≤ lam)
    (hmass₁_pos : ∫ x, μ₁_pos x ∂ν_k ≤ ∫ x, max ((f x).re) 0 ∂ν_k)
    (hmass₁_neg : ∫ x, μ₁_neg x ∂ν_k ≤ ∫ x, max (-(f x).re) 0 ∂ν_k)
    (hmass₂_pos : ∫ x, μ₂_pos x ∂ν_k ≤ ∫ x, max ((f x).im) 0 ∂ν_k)
    (hmass₂_neg : ∫ x, μ₂_neg x ∂ν_k ≤ ∫ x, max (-(f x).im) 0 ∂ν_k)
    {Ω Ω_sharp : Set X}
    (hΩ : ENNReal.ofReal lam * ν_k Ω ≤
      ENNReal.ofReal (∫ x, (|(f x).re| + |(f x).im|) ∂ν_k))
    (hΩ_sharp : ν_k Ω_sharp ≤ ENNReal.ofReal (M_k + 1) * ν_k Ω)
    (houtside : ∀ᵐ x ∂ν_k, x ∉ Ω_sharp →
      N_T f x ≤ Real.sqrt (‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
        ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2))
    (hT_int : Integrable (fun x => ‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
      ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2) ν_k)
    (hT_l2 : ∫ x, (‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 +
        ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2) ∂ν_k ≤
      ∫ x, ((μ₁_pos x - μ₁_neg x) ^ 2 + (μ₂_pos x - μ₂_neg x) ^ 2) ∂ν_k) :
    ENNReal.ofReal lam * ν_k {x | lam < N_T f x} ≤
      ENNReal.ofReal ((M_k + 2) * ∫ x, (|(f x).re| + |(f x).im|) ∂ν_k) := by
  let G : X → ℝ := fun x =>
    ‖T (fun y => μ₁_pos y - μ₁_neg y) x‖ ^ 2 + ‖T (fun y => μ₂_pos y - μ₂_neg y) x‖ ^ 2
  let S : ℝ := ∫ x, (|(f x).re| + |(f x).im|) ∂ν_k
  have hS_nn : 0 ≤ S := integral_nonneg fun x => by positivity
  have hclamp := (four_quadrant_clamping_integral_le ν_k hf hμ₁_pos_int hμ₁_neg_int
    hμ₂_pos_int hμ₂_neg_int hμ₁_pos hμ₁_neg hμ₂_pos hμ₂_neg
    hmass₁_pos hmass₁_neg hmass₂_pos hmass₂_neg).2
  have hG_le : ∫ x, G x ∂ν_k ≤ lam * S := hT_l2.trans hclamp
  have hG_nn : ∀ x, 0 ≤ G x := fun x => by positivity
  let B : Set X := {x | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (G x)}
  have hG_meas : AEMeasurable (fun x => ENNReal.ofReal (G x)) ν_k :=
    hT_int.aemeasurable.ennreal_ofReal
  have hcheb_sq : ENNReal.ofReal (lam ^ 2) * ν_k B ≤ ENNReal.ofReal (lam * S) := by
    calc
      ENNReal.ofReal (lam ^ 2) * ν_k B
        ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂ν_k := mul_meas_ge_le_lintegral₀ hG_meas _
      _ = ENNReal.ofReal (∫ x, G x ∂ν_k) :=
          (ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall hG_nn)).symm
      _ ≤ ENNReal.ofReal (lam * S) := ENNReal.ofReal_le_ofReal hG_le
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_netop : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcheb : ENNReal.ofReal lam * ν_k B ≤ ENNReal.ofReal S := by
    have hmul : ENNReal.ofReal lam * (ENNReal.ofReal lam * ν_k B) ≤
        ENNReal.ofReal lam * ENNReal.ofReal S := by
      calc
        ENNReal.ofReal lam * (ENNReal.ofReal lam * ν_k B)
          = ENNReal.ofReal (lam ^ 2) * ν_k B := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, sq]
        _ ≤ ENNReal.ofReal (lam * S) := hcheb_sq
        _ = ENNReal.ofReal lam * ENNReal.ofReal S := ENNReal.ofReal_mul hlam.le
    calc
      ENNReal.ofReal lam * ν_k B
        = ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam) * (ENNReal.ofReal lam * ν_k B) := by
            rw [ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
      _ = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * (ENNReal.ofReal lam * ν_k B)) :=
            mul_assoc _ _ _
      _ ≤ (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * ENNReal.ofReal S) :=
            mul_le_mul_of_nonneg_left hmul zero_le
      _ = ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam) * ENNReal.ofReal S :=
            (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal S := by
            rw [ENNReal.inv_mul_cancel hlam_ne0 hlam_netop, one_mul]
  have hΩ_sharp_bound : ENNReal.ofReal lam * ν_k Ω_sharp ≤ ENNReal.ofReal ((M_k + 1) * S) := by
    calc
      ENNReal.ofReal lam * ν_k Ω_sharp
        ≤ ENNReal.ofReal lam * (ENNReal.ofReal (M_k + 1) * ν_k Ω) := by gcongr
      _ = ENNReal.ofReal (M_k + 1) * (ENNReal.ofReal lam * ν_k Ω) := by ring
      _ ≤ ENNReal.ofReal (M_k + 1) * ENNReal.ofReal S := by gcongr
      _ = ENNReal.ofReal ((M_k + 1) * S) := (ENNReal.ofReal_mul (by linarith)).symm
  let N₀ : Set X := {x | ¬ (x ∉ Ω_sharp → N_T f x ≤ Real.sqrt (G x))}
  have hN₀ : ν_k N₀ = 0 := by rwa [ae_iff] at houtside
  have hsub : {x | lam < N_T f x} ⊆ (Ω_sharp ∪ B) ∪ N₀ := by
    intro x hx
    by_cases hxΩ : x ∈ Ω_sharp
    · exact Or.inl (Or.inl hxΩ)
    · by_cases hxN : x ∈ N₀
      · exact Or.inr hxN
      · have hxN' : x ∉ Ω_sharp → N_T f x ≤ Real.sqrt (G x) := not_not.mp hxN
        have hlt_sqrt : lam < Real.sqrt (G x) := lt_of_lt_of_le hx (hxN' hxΩ)
        have hsq_lt : lam ^ 2 < G x := by
          have hmul_lt : lam ^ 2 < Real.sqrt (G x) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (G x)]
          rwa [Real.sq_sqrt (hG_nn x)] at hmul_lt
        exact Or.inl (Or.inr (ENNReal.ofReal_le_ofReal hsq_lt.le))
  have hmeas_le : ν_k {x | lam < N_T f x} ≤ ν_k Ω_sharp + ν_k B := by
    calc
      ν_k {x | lam < N_T f x}
        ≤ ν_k ((Ω_sharp ∪ B) ∪ N₀) := measure_mono hsub
      _ ≤ ν_k (Ω_sharp ∪ B) + ν_k N₀ := measure_union_le _ _
      _ = ν_k (Ω_sharp ∪ B) := by rw [hN₀, add_zero]
      _ ≤ ν_k Ω_sharp + ν_k B := measure_union_le _ _
  calc
    ENNReal.ofReal lam * ν_k {x | lam < N_T f x}
      ≤ ENNReal.ofReal lam * (ν_k Ω_sharp + ν_k B) := by gcongr
    _ = ENNReal.ofReal lam * ν_k Ω_sharp + ENNReal.ofReal lam * ν_k B := mul_add _ _ _
    _ ≤ ENNReal.ofReal ((M_k + 1) * S) + ENNReal.ofReal S := add_le_add hΩ_sharp_bound hcheb
    _ = ENNReal.ofReal ((M_k + 2) * S) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) hS_nn) hS_nn]
        ring_nf

/-- **Universal `U(1)` Phase-Averaging Upgrade for Reflected Dunkl–Schrödinger Operators
(`the accompanying exposition Proposition 3.1(1)`, eq. `(3.1)`):**
averaging `ENNReal.ofReal lam * ν_k {lam < N_T(e^{iθ} f)} ≤ ENNReal.ofReal ((M_k + 2) * S(e^{iθ} f))`
over `θ ∈ [0, 2π]` via Fubini–Tonelli (`ComplexEightOverPi`) yields the complex weak-`(1, 1)` bound
`≤ (4 / π) * (M_k + 2)` on arbitrary measure spaces `(X, ν_k)`. -/
theorem dunkl_schrodinger_complex_phase_upgrade {X : Type*} [MeasurableSpace X]
    (ν_k : Measure X) (N_T : (X → ℂ) → X → ℝ) {f : X → ℂ} (hf : Integrable f ν_k)
    {M_k lam : ℝ} (hM_k : 0 ≤ M_k) (hlam : 0 < lam)
    (hphase : ∀ (θ : ℝ) (x : X),
      N_T (fun y => Complex.exp (θ * Complex.I) * f y) x = N_T f x)
    (hquad : ∀ θ : ℝ,
      ENNReal.ofReal lam *
          ν_k {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} ≤
        ENNReal.ofReal ((M_k + 2) * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂ν_k)) :
    ENNReal.ofReal lam * ν_k {x | lam < N_T f x} ≤
      ENNReal.ofReal ((4 / Real.pi) * (M_k + 2)) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
  have hfin : ν_k {x | lam < N_T f x} ≠ ⊤ := by
    have h0 := hquad 0
    have heq : {x | lam < N_T (fun y => Complex.exp ((0 : ℝ) * Complex.I) * f y) x} =
        {x | lam < N_T f x} := by ext x; simp
    rw [heq] at h0
    have hlt_top : ENNReal.ofReal lam * ν_k {x | lam < N_T f x} < ⊤ :=
      lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
    have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
    intro htop
    rw [htop, ENNReal.mul_top hlam_ne0] at hlt_top
    exact lt_irrefl _ hlt_top
  have hquad_real : ∀ θ : ℝ,
      lam * (ν_k {x | lam < N_T f x}).toReal ≤
        (M_k + 2) * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂ν_k := by
    intro θ
    have hθ := hquad θ
    have hset_eq : {x | lam < N_T (fun y => Complex.exp (θ * Complex.I) * f y) x} =
        {x | lam < N_T f x} := by
      ext x
      simp [hphase θ x]
    rw [hset_eq] at hθ
    have hS_nn : 0 ≤ (M_k + 2) * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
        |(Complex.exp (θ * Complex.I) * f x).im|) ∂ν_k :=
      mul_nonneg (by linarith) (integral_nonneg fun x => by positivity)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, ENNReal.toReal_ofReal hS_nn] at htr
  obtain ⟨hint_S, hval_S⟩ := fubini_integral_phase_l1_eq_eight_mul_integral_norm ν_k hf
  have hle_pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_ineq := intervalIntegral.integral_mono_on hle_pi
    intervalIntegrable_const (hint_S.const_mul (M_k + 2)) (fun θ _ => hquad_real θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, hval_S] at hint_ineq
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [← le_div_iff₀' h2pi_pos] at hint_ineq
  have hreal : lam * (ν_k {x | lam < N_T f x}).toReal ≤
      ((4 / Real.pi) * (M_k + 2)) * ∫ x, ‖f x‖ ∂ν_k := by
    calc
      lam * (ν_k {x | lam < N_T f x}).toReal
        ≤ ((M_k + 2) * (8 * ∫ x, ‖f x‖ ∂ν_k)) / (2 * Real.pi) := hint_ineq
      _ = ((4 / Real.pi) * (M_k + 2)) * ∫ x, ‖f x‖ ∂ν_k := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
  have hnorm_eq : ENNReal.ofReal (∫ x, ‖f x‖ ∂ν_k) = ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp_rw [ofReal_norm]
  calc
    ENNReal.ofReal lam * ν_k {x | lam < N_T f x}
      = ENNReal.ofReal (lam * (ν_k {x | lam < N_T f x}).toReal) := by
          rw [ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (((4 / Real.pi) * (M_k + 2)) * ∫ x, ‖f x‖ ∂ν_k) :=
          ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((4 / Real.pi) * (M_k + 2)) * ENNReal.ofReal (∫ x, ‖f x‖ ∂ν_k) :=
          ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal ((4 / Real.pi) * (M_k + 2)) * ∫⁻ x, ‖f x‖ₑ ∂ν_k := by
          rw [hnorm_eq]

/-- **Headline Complex Dunkl–Schrödinger Weak-`(1, 1)` Bound `≤ (4 / π) * (M_k + 2)`
(`the accompanying exposition Proposition 3.1(1)`, eq. `(3.1)`):**
for any real-linear Dunkl–Schrödinger Riesz operator `R_{k, V} : (X → ℝ) → X → H` into a real
inner product space `H`, Hermitian cross-term cancellation (`ComplexEightOverPi`) gives automatic
`U(1)` phase invariance and proves
`HasWeakOneOneBound ν_k (fun x => ENNReal.ofReal |R_{k,V} f(x)|_{H ⊗ ℂ}) (∫⁻ x, ‖f x‖ₑ ∂ν_k)
  ((4 / π) * (M_k + 2))`. -/
theorem dunkl_schrodinger_complex_hasWeakOneOneBound {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R_kV : (X → ℝ) → X → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_kV (fun y => a * g₁ y - b * g₂ y) x = a • R_kV g₁ x - b • R_kV g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_kV (fun y => a * g₁ y + b * g₂ y) x = a • R_kV g₁ x + b • R_kV g₂ x)
    {f : X → ℂ} (hf : Integrable f ν_k) {M_k : ℝ} (hM_k : 0 ≤ M_k)
    (hquad : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      ENNReal.ofReal lam *
          ν_k {x | lam < Real.sqrt
            (‖R_kV (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             ‖R_kV (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal ((M_k + 2) * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂ν_k)) :
    HasWeakOneOneBound ν_k
      (fun x => ENNReal.ofReal (Real.sqrt
        (‖R_kV (fun y => (f y).re) x‖ ^ 2 + ‖R_kV (fun y => (f y).im) x‖ ^ 2)))
      (∫⁻ x, ‖f x‖ₑ ∂ν_k)
      ((4 / Real.pi) * (M_k + 2)) := by
  let N_R : (X → ℂ) → X → ℝ := fun g x =>
    Real.sqrt (‖R_kV (fun y => (g y).re) x‖ ^ 2 + ‖R_kV (fun y => (g y).im) x‖ ^ 2)
  intro lam hlam
  have hset : {x | ENNReal.ofReal lam < ENNReal.ofReal (N_R f x)} = {x | lam < N_R f x} := by
    ext x
    simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
  rw [hset]
  refine dunkl_schrodinger_complex_phase_upgrade ν_k N_R hf hM_k hlam (fun θ x => ?_) (hquad lam hlam)
  dsimp only [N_R]
  have hre : (fun y => (Complex.exp (θ * Complex.I) * f y).re) =
      fun y => Real.cos θ * (f y).re - Real.sin θ * (f y).im := by
    ext y
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : (fun y => (Complex.exp (θ * Complex.I) * f y).im) =
      fun y => Real.sin θ * (f y).re + Real.cos θ * (f y).im := by
    ext y
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him, hlin_sub, hlin_add]
  exact phase_rotation_sqrt_norm_sq_add_eq _ _ θ

/-- **`G`-Invariant & Euclidean Complex Schrödinger Specialization `M_k = 0 ⟹ ≤ 8 / π`
(`the accompanying exposition Proposition 3.1(2)`):**
at `M_k = 0`, `(4 / π) * (M_k + 2) = 8 / π`. -/
theorem dunkl_schrodinger_invariant_complex_hasWeakOneOneBound_eight_div_pi
    {X H : Type*} [MeasurableSpace X]
    (ν_k : Measure X) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R_kV : (X → ℝ) → X → H)
    (hlin_sub : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_kV (fun y => a * g₁ y - b * g₂ y) x = a • R_kV g₁ x - b • R_kV g₂ x)
    (hlin_add : ∀ (a b : ℝ) (g₁ g₂ : X → ℝ) (x : X),
      R_kV (fun y => a * g₁ y + b * g₂ y) x = a • R_kV g₁ x + b • R_kV g₂ x)
    {f : X → ℂ} (hf : Integrable f ν_k)
    (hquad : ∀ (lam : ℝ), 0 < lam → ∀ θ : ℝ,
      ENNReal.ofReal lam *
          ν_k {x | lam < Real.sqrt
            (‖R_kV (fun y => (Complex.exp (θ * Complex.I) * f y).re) x‖ ^ 2 +
             ‖R_kV (fun y => (Complex.exp (θ * Complex.I) * f y).im) x‖ ^ 2)} ≤
        ENNReal.ofReal (2 * ∫ x, (|(Complex.exp (θ * Complex.I) * f x).re| +
          |(Complex.exp (θ * Complex.I) * f x).im|) ∂ν_k)) :
    HasWeakOneOneBound ν_k
      (fun x => ENNReal.ofReal (Real.sqrt
        (‖R_kV (fun y => (f y).re) x‖ ^ 2 + ‖R_kV (fun y => (f y).im) x‖ ^ 2)))
      (∫⁻ x, ‖f x‖ₑ ∂ν_k)
      (8 / Real.pi) := by
  have h0 := dunkl_schrodinger_complex_hasWeakOneOneBound ν_k R_kV hlin_sub hlin_add hf
    (le_rfl : (0 : ℝ) ≤ 0) (by simpa using hquad)
  have hconst : (4 / Real.pi) * ((0 : ℝ) + 2) = 8 / Real.pi := by ring
  rwa [hconst] at h0

/-!
## 2. Gaussian OU Variance-Scaling Dictionary `≤ 4` vs `≤ 2`, Hermite Chaos `+2I` Shift, &
Holomorphic OU `p = 1` Sector Collapse
(`the accompanying exposition Proposition 4.1`, `GMMST 2003` eq. `(1.1)`, & `the accompanying exposition Obstruction C2.3` eq. `(2.9)`)
-/

/-- Exact order-2 calculus scaling identity under `z = √2 * x` (`(U g) z = g (z / √2)`,
`(U⁻¹ h) x = h (√2 * x)`): for any smooth `h : ℝ → ℝ`,
`deriv (deriv (fun x => h (√2 * x))) x = 2 * deriv (deriv h) (√2 * x)`, i.e.,
`U (∂²_x (U⁻¹ h)) z = 2 * ∂²_z h z` (`the accompanying exposition Proposition 4.1(1)`, line 148). -/
theorem ou_variance_rescaling_second_deriv (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (z : ℝ) :
    deriv (deriv (fun x => h (Real.sqrt 2 * x))) (z / Real.sqrt 2) =
      2 * deriv (deriv h) z := by
  have hd1 : ∀ x : ℝ, deriv (fun y => h (Real.sqrt 2 * y)) x =
      Real.sqrt 2 * deriv h (Real.sqrt 2 * x) := by
    intro x
    have hdiff_h : DifferentiableAt ℝ h (Real.sqrt 2 * x) :=
      (hh.differentiable (by decide)).differentiableAt
    have hdiff_mul : DifferentiableAt ℝ (fun y : ℝ => Real.sqrt 2 * y) x :=
      differentiableAt_id.const_mul (Real.sqrt 2)
    have hc := deriv_comp x hdiff_h hdiff_mul
    have hlin : deriv (fun y : ℝ => Real.sqrt 2 * y) x = Real.sqrt 2 := by
      simp
    rw [Function.comp_def] at hc
    rw [hc, hlin, mul_comm]
  have hd1_eq : deriv (fun y => h (Real.sqrt 2 * y)) =
      fun x => Real.sqrt 2 * deriv h (Real.sqrt 2 * x) := funext hd1
  rw [hd1_eq]
  have hdiff_dh : DifferentiableAt ℝ (deriv h) (Real.sqrt 2 * (z / Real.sqrt 2)) := by
    have hcd1 : ContDiff ℝ 1 (deriv h) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hh
      exact hh.2.2
    exact (hcd1.differentiable (by decide)).differentiableAt
  have hdiff_mul : DifferentiableAt ℝ (fun y : ℝ => Real.sqrt 2 * y) (z / Real.sqrt 2) :=
    differentiableAt_id.const_mul (Real.sqrt 2)
  have hcomp : DifferentiableAt ℝ (fun x => deriv h (Real.sqrt 2 * x)) (z / Real.sqrt 2) :=
    hdiff_dh.comp (z / Real.sqrt 2) hdiff_mul
  rw [deriv_const_mul (Real.sqrt 2) hcomp]
  have hc2 := deriv_comp (z / Real.sqrt 2) hdiff_dh hdiff_mul
  rw [Function.comp_def] at hc2
  have hlin2 : deriv (fun y : ℝ => Real.sqrt 2 * y) (z / Real.sqrt 2) = Real.sqrt 2 := by
    simp
  rw [hc2, hlin2]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hz : Real.sqrt 2 * (z / Real.sqrt 2) = z := mul_div_cancel₀ z hsqrt2_ne
  rw [hz]
  calc
    Real.sqrt 2 * (deriv (deriv h) z * Real.sqrt 2)
      = (Real.sqrt 2 * Real.sqrt 2) * deriv (deriv h) z := by ring
    _ = 2 * deriv (deriv h) z := by rw [Real.mul_self_sqrt (by norm_num)]

/-- General positive scalar law for `HasWeakOneOneBound`: scaling `F` by `a > 0` scales the
weak-`(1, 1)` constant `C` to `a * C`. -/
theorem hasWeakOneOneBound_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ENNReal) (L1norm : ENNReal) {a C : ℝ} (ha : 0 < a)
    (hF : HasWeakOneOneBound μ F L1norm C) :
    HasWeakOneOneBound μ (fun x => ENNReal.ofReal a * F x) L1norm (a * C) := by
  intro lam hlam
  have ha_ne0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have ha_netop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlam_eq : ENNReal.ofReal lam = ENNReal.ofReal a * ENNReal.ofReal (lam / a) := by
    rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ lam ha.ne']
  have hset : {x | ENNReal.ofReal lam < ENNReal.ofReal a * F x} =
      {x | ENNReal.ofReal (lam / a) < F x} := by
    ext x
    change ENNReal.ofReal lam < ENNReal.ofReal a * F x ↔ ENNReal.ofReal (lam / a) < F x
    rw [hlam_eq]
    constructor <;> intro h <;> contrapose! h
    · exact mul_le_mul_of_nonneg_left h zero_le
    · calc
        F x = ((ENNReal.ofReal a)⁻¹ * ENNReal.ofReal a) * F x := by
            rw [ENNReal.inv_mul_cancel ha_ne0 ha_netop, one_mul]
        _ = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * F x) := mul_assoc _ _ _
        _ ≤ (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * ENNReal.ofReal (lam / a)) :=
            mul_le_mul_of_nonneg_left h zero_le
        _ = ((ENNReal.ofReal a)⁻¹ * ENNReal.ofReal a) * ENNReal.ofReal (lam / a) :=
            (mul_assoc _ _ _).symm
        _ = ENNReal.ofReal (lam / a) := by
            rw [ENNReal.inv_mul_cancel ha_ne0 ha_netop, one_mul]
  rw [hset, hlam_eq, mul_assoc]
  calc
    ENNReal.ofReal a * (ENNReal.ofReal (lam / a) * μ {x | ENNReal.ofReal (lam / a) < F x})
      ≤ ENNReal.ofReal a * (ENNReal.ofReal C * L1norm) :=
        mul_le_mul_of_nonneg_left (hF (lam / a) (div_pos hlam ha)) zero_le
    _ = (ENNReal.ofReal a * ENNReal.ofReal C) * L1norm := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (a * C) * L1norm := by rw [← ENNReal.ofReal_mul ha.le]

/-- **Gaussian Variance-Scaling Dictionary on Weak-`(1, 1)` Norms (`the accompanying exposition Proposition 4.1(1)`,
line 148):**
scaling a normed-space-valued operator `T` by factor `2` (`2 • T`, corresponding to
`∂²_{x_i x_j}(-L)⁻¹ P₀^⊥ = 2 D²_{x_i x_j}(-L)⁻¹ P₀^⊥` under `Q = I, B = -I`) scales:
1. the real weak-`(1, 1)` bound from `≤ 2` to `≤ 4`, and
2. the complex weak-`(1, 1)` bound from `≤ 8 / π` to `≤ 16 / π`. -/
theorem ou_variance_scaling_weakOneOne_two_to_four_and_sixteen_div_pi
    {X H : Type*} [MeasurableSpace X] (μ : Measure X)
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (T : (X → ℝ) → X → H) (N_T : (X → ℂ) → X → ℝ)
    (f_real : X → ℝ) (f_cplx : X → ℂ)
    (hreal : HasWeakOneOneBound μ (fun x => ‖T f_real x‖ₑ) (∫⁻ x, ‖f_real x‖ₑ ∂μ) 2)
    (hcplx : HasWeakOneOneBound μ (fun x => ENNReal.ofReal (N_T f_cplx x))
      (∫⁻ x, ‖f_cplx x‖ₑ ∂μ) (8 / Real.pi)) :
    HasWeakOneOneBound μ (fun x => ‖(2 : ℝ) • T f_real x‖ₑ) (∫⁻ x, ‖f_real x‖ₑ ∂μ) 4 ∧
      HasWeakOneOneBound μ (fun x => ENNReal.ofReal (2 * N_T f_cplx x))
        (∫⁻ x, ‖f_cplx x‖ₑ ∂μ) (16 / Real.pi) := by
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  constructor
  · have h2 := hasWeakOneOneBound_const_mul μ (fun x => ‖T f_real x‖ₑ)
      (∫⁻ x, ‖f_real x‖ₑ ∂μ) (by norm_num : (0 : ℝ) < 2) hreal
    have hfun : (fun x => ‖(2 : ℝ) • T f_real x‖ₑ) =
        fun x => ENNReal.ofReal 2 * ‖T f_real x‖ₑ := by
      ext x
      rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num)]
    rw [hfun, ← h4]
    exact h2
  · have h2 := hasWeakOneOneBound_const_mul μ (fun x => ENNReal.ofReal (N_T f_cplx x))
      (∫⁻ x, ‖f_cplx x‖ₑ ∂μ) (by norm_num : (0 : ℝ) < 2) hcplx
    have hfun : (fun x => ENNReal.ofReal (2 * N_T f_cplx x)) =
        fun x => ENNReal.ofReal 2 * ENNReal.ofReal (N_T f_cplx x) := by
      ext x
      exact ENNReal.ofReal_mul (by norm_num)
    have hconst : (2 : ℝ) * (8 / Real.pi) = 16 / Real.pi := by ring
    rw [hfun, ← hconst]
    exact h2

/-- Measure-preserving coordinate rescaling (`z = √2 • x`) transfers `HasWeakOneOneBound`
with factor `2` when `T_x (f ∘ Φ) x = (2 : ℝ) • T_z f (Φ x)` (`Proposition 4.1(1)`). -/
theorem ou_measurePreserving_rescaling_weakOneOne_le_four
    {X Z H : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ_x : Measure X} {μ_z : Measure Z} {Φ : X → Z}
    (hΦ : MeasurePreserving Φ μ_x μ_z)
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (T_x : (X → ℝ) → X → H) (T_z : (Z → ℝ) → Z → H)
    {f : Z → ℝ} (hf_meas : AEMeasurable (fun z => ‖f z‖ₑ) μ_z)
    (hT_meas : ∀ lam : ℝ, NullMeasurableSet {z | ENNReal.ofReal lam < ‖(2 : ℝ) • T_z f z‖ₑ} μ_z)
    (hconj : ∀ x, T_x (f ∘ Φ) x = (2 : ℝ) • T_z f (Φ x))
    (hz_bound : HasWeakOneOneBound μ_z (fun z => ‖T_z f z‖ₑ) (∫⁻ z, ‖f z‖ₑ ∂μ_z) 2) :
    HasWeakOneOneBound μ_x (fun x => ‖T_x (f ∘ Φ) x‖ₑ) (∫⁻ x, ‖(f ∘ Φ) x‖ₑ ∂μ_x) 4 := by
  have hz_four : HasWeakOneOneBound μ_z (fun z => ‖(2 : ℝ) • T_z f z‖ₑ)
      (∫⁻ z, ‖f z‖ₑ ∂μ_z) 4 := by
    have h4 : (2 : ℝ) * 2 = 4 := by norm_num
    have h2 := hasWeakOneOneBound_const_mul μ_z (fun z => ‖T_z f z‖ₑ)
      (∫⁻ z, ‖f z‖ₑ ∂μ_z) (by norm_num : (0 : ℝ) < 2) hz_bound
    have hfun : (fun z => ‖(2 : ℝ) • T_z f z‖ₑ) =
        fun z => ENNReal.ofReal 2 * ‖T_z f z‖ₑ := by
      ext z
      rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num)]
    rw [hfun, ← h4]
    exact h2
  intro lam hlam
  have hset : {x | ENNReal.ofReal lam < ‖T_x (f ∘ Φ) x‖ₑ} =
      Φ ⁻¹' {z | ENNReal.ofReal lam < ‖(2 : ℝ) • T_z f z‖ₑ} := by
    ext x
    simp [hconj x]
  have hlint : ∫⁻ x, ‖(f ∘ Φ) x‖ₑ ∂μ_x = ∫⁻ z, ‖f z‖ₑ ∂μ_z := by
    have hmap : AEMeasurable (fun z => ‖f z‖ₑ) (μ_x.map Φ) := by rwa [hΦ.map_eq]
    exact (lintegral_map' hmap hΦ.measurable.aemeasurable).symm.trans (by rw [hΦ.map_eq])
  rw [hset, hΦ.measure_preimage (hT_meas lam), hlint]
  exact hz_four lam hlam

/-- Exact `L²` Hermite chaos norms and asymptotic limits
(`Proposition 4.1(1)–(2)` & `verification note accompanying exposition` §2.4):
* Normalized chaos norm `√((k - 1) / k) ≤ 1` (`k ≥ 1`) with limit `1` as `k → ∞`,
* Unscaled `Q = I, B = -I` chaos norm `2 * √((k - 1) / k) ≤ 2` (`k ≥ 1`) with limit `2` as `k → ∞`,
* Joint Hessian-gradient chaos norm `(1 - 1 / k) + 1 / k = 1`. -/
theorem ou_hermite_chaos_L2_norms_and_limits :
    (∀ k : ℕ, 1 ≤ k → Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) ≤ 1) ∧
    (∀ k : ℕ, 1 ≤ k → 2 * Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) ≤ 2) ∧
    (∀ k : ℕ, 1 ≤ k → (1 - 1 / (k : ℝ)) + 1 / (k : ℝ) = 1) ∧
    Tendsto (fun k : ℕ => Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) atTop (nhds 1) ∧
    Tendsto (fun k : ℕ => 2 * Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) atTop (nhds 2) := by
  have hle1 : ∀ k : ℕ, 1 ≤ k → Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) ≤ 1 := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    calc
      Real.sqrt (((k : ℝ) - 1) / (k : ℝ))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ((div_le_one hk_pos).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  have hlim_frac : Tendsto (fun k : ℕ => ((k : ℝ) - 1) / (k : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp [hk_ne]
  have hlim_sqrt : Tendsto (fun k : ℕ => Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) atTop (nhds 1) := by
    have h : Tendsto (fun k : ℕ => Real.sqrt (((k : ℝ) - 1) / (k : ℝ)))
        atTop (nhds (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp hlim_frac
    rwa [Real.sqrt_one] at h
  refine ⟨hle1, fun k hk => by linarith [hle1 k hk], fun _ _ => by ring, hlim_sqrt, ?_⟩
  have h2 : Tendsto (fun k : ℕ => 2 * Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) atTop (nhds (2 * 1)) :=
    hlim_sqrt.const_mul 2
  rwa [mul_one] at h2

/-- **Hermite Chaos Multi-Index Identity (`the accompanying exposition Proposition 4.1(2)`, proof line 155):**
for every multi-index `γ : Fin n → ℕ` with total degree `k = ∑ i, γ i`,
`∑ i, ∑ j, γ_i * (γ_j - δ_{ij}) = k² - k`, and every summand `γ_i * (γ_j - δ_{ij})` is
nonnegative. -/
theorem hermite_multiIndex_double_sum_eq {n : ℕ} (γ : Fin n → ℕ) :
    (∀ i j : Fin n, 0 ≤ (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) ∧
    (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) =
      ((∑ i : Fin n, γ i : ℕ) : ℝ) ^ 2 - ((∑ i : Fin n, γ i : ℕ) : ℝ) := by
  constructor
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos (γ i) with h0 | hpos
      · simp [h0]
      · have hge1 : (1 : ℝ) ≤ (γ i : ℝ) := by exact_mod_cast hpos
        exact mul_nonneg (by positivity) (by linarith)
    · simp only [hij, ↓reduceIte, sub_zero]
      positivity
  · have hcast : ((∑ i : Fin n, γ i : ℕ) : ℝ) = ∑ i : Fin n, (γ i : ℝ) := Nat.cast_sum _ _
    rw [hcast]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) =
          (γ i : ℝ) * (∑ j : Fin n, (γ j : ℝ)) - (γ i : ℝ) := by
      intro i
      have h1 : (∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) =
          (∑ j : Fin n, (γ i : ℝ) * (γ j : ℝ)) -
            ∑ j : Fin n, (if i = j then (γ i : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij, mul_sub]
      rw [h1, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ i (fun _ => (γ i : ℝ))]
      simp
    calc
      (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0))
        = ∑ i : Fin n, ((γ i : ℝ) * (∑ j : Fin n, (γ j : ℝ)) - (γ i : ℝ)) :=
          Finset.sum_congr rfl fun i _ => hinner i
      _ = (∑ i : Fin n, (γ i : ℝ) * (∑ j : Fin n, (γ j : ℝ))) - ∑ i : Fin n, (γ i : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ i : Fin n, (γ i : ℝ)) ^ 2 - ∑ i : Fin n, (γ i : ℝ) := by
          rw [← Finset.sum_mul, sq]

/-- **Hermite Chaos Divided Identities (`the accompanying exposition Proposition 4.1(2)`, eqs. `(4.2)`–`(4.3)`):**
for any `γ : Fin n → ℕ` with total degree `k = ∑ i, γ i`:
1. `(4.2)`: when `1 ≤ k`, dividing by `k²` gives `1 - 1 / k` (both directly and as the squared
   Hilbert–Schmidt sum `∑_{i, j} (√(γ_i (γ_j - δ_{ij})) / k)² = 1 - 1 / k`),
2. `(4.3)` at `k = 1`: `∑_{i, j} γ_i (γ_j - δ_{ij}) = 0`,
3. `(4.3)` for `2 ≤ k`: dividing by `k (k - 1)` gives `1` (both directly and as
   `∑_{i, j} (√(γ_i (γ_j - δ_{ij})) / √(k (k - 1)))² = 1`). -/
theorem hermite_chaos_hessian_vs_iterated_riesz {n : ℕ} (γ : Fin n → ℕ) :
    (1 ≤ ∑ i : Fin n, γ i →
      (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
          ((∑ i : Fin n, γ i : ℕ) : ℝ) ^ 2 =
        1 - 1 / ((∑ i : Fin n, γ i : ℕ) : ℝ) ∧
      (∑ i : Fin n, ∑ j : Fin n,
          (Real.sqrt ((γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
            ((∑ i : Fin n, γ i : ℕ) : ℝ)) ^ 2) =
        1 - 1 / ((∑ i : Fin n, γ i : ℕ) : ℝ)) ∧
    (∑ i : Fin n, γ i = 1 →
      (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) = 0) ∧
    (2 ≤ ∑ i : Fin n, γ i →
      (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
          (((∑ i : Fin n, γ i : ℕ) : ℝ) * (((∑ i : Fin n, γ i : ℕ) : ℝ) - 1)) = 1 ∧
      (∑ i : Fin n, ∑ j : Fin n,
          (Real.sqrt ((γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
            Real.sqrt (((∑ i : Fin n, γ i : ℕ) : ℝ) * (((∑ i : Fin n, γ i : ℕ) : ℝ) - 1))) ^ 2) =
        1) := by
  obtain ⟨hnn, hsum⟩ := hermite_multiIndex_double_sum_eq γ
  set k : ℕ := ∑ i : Fin n, γ i
  refine ⟨fun hk1 => ?_, fun hk_eq1 => ?_, fun hk2 => ?_⟩
  · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hdiv1 : ((k : ℝ) ^ 2 - (k : ℝ)) / (k : ℝ) ^ 2 = 1 - 1 / (k : ℝ) := by
      field_simp [hk_ne]
    refine ⟨by rw [hsum, hdiv1], ?_⟩
    have hsq_eq : (∑ i : Fin n, ∑ j : Fin n,
        (Real.sqrt ((γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) / (k : ℝ)) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
          (k : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt (hnn i j)]
    rw [hsq_eq, hsum, hdiv1]
  · rw [hsum, hk_eq1]
    norm_num
  · have hk_pos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hprod_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hdiv2 : ((k : ℝ) ^ 2 - (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 := by
      have hnum : (k : ℝ) ^ 2 - (k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by ring
      rw [hnum, div_self hprod_pos.ne']
    refine ⟨by rw [hsum, hdiv2], ?_⟩
    have hsq_eq : (∑ i : Fin n, ∑ j : Fin n,
        (Real.sqrt ((γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
          Real.sqrt ((k : ℝ) * ((k : ℝ) - 1))) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, (γ i : ℝ) * ((γ j : ℝ) - if i = j then 1 else 0)) /
          ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt (hnn i j), Real.sq_sqrt hprod_pos.le]
    rw [hsq_eq, hsum, hdiv2]

/-- **Exact `+2I` Iterated Riesz Shift Identity (`the accompanying exposition Proposition 4.1(2)` line 153 &
`verification note accompanying exposition` §2.4, line 94):**
because `H_{OU, ij} h_γ` has chaos degree `k - 2` on which `L_{OU} + 2I` acts as `(k - 2) + 2 = k`,
the spectral shift `(I - (L_{OU} + 2I)⁻¹)^{-1/2}` multiplies `1 / k` by
`(1 - 1 / ((k - 2) + 2)) ^ (-1/2)`, giving `1 / √(k(k - 1))` identically for all `k ≥ 2`. -/
theorem ou_iterated_riesz_plus_two_shift_eq {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (((k : ℝ) - 2) + 2)) ^ (-(1 / 2 : ℝ)) * (1 / (k : ℝ)) =
      1 / Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hkm1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hshift : ((k : ℝ) - 2) + 2 = (k : ℝ) := by ring
  have hfrac : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [hk_pos.ne']
  have hfrac_pos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos hkm1_pos hk_pos
  rw [hshift, hfrac, Real.rpow_neg hfrac_pos.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div hkm1_pos.le, inv_div]
  have hsqrt_k_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsqrt_km1_ne : Real.sqrt ((k : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hkm1_pos).ne'
  calc
    (Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) - 1)) * (1 / (k : ℝ))
      = (Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) - 1)) *
          (1 / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) := by
          rw [Real.mul_self_sqrt hk_pos.le]
    _ = 1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by
          field_simp [hsqrt_k_ne, hsqrt_km1_ne]
    _ = 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) := by
          rw [Real.sqrt_mul hk_pos.le]

/-- **Epperson Holomorphic Ornstein–Uhlenbeck Sector Collapse at `p = 1`
(`García-Cuerva–Mauceri–Meda–Sjögren–Torrea 2003`, eq. `(1.1)`, p. 219; `the accompanying exposition` eq. `(5.2)`):**
at `p = 1`, Epperson's holomorphy angle `φ_p = arccos |2 / p - 1|` equals `0` (`tan φ_1 = 0`),
collapsing the boundedness sector `|sin y| ≤ tan φ_1 * sinh x` (`x ≥ 0`) to `sin y = 0`
(`y ∈ π ℤ`), while `z = i m π` (`m ∈ ℤ`) are periodic focal zeroes of `1 - e^{-2z}`. -/
theorem epperson_holomorphy_sector_collapse_at_p_eq_one :
    Real.arccos |(2 : ℝ) / 1 - 1| = 0 ∧
    Real.tan (Real.arccos |(2 : ℝ) / 1 - 1|) = 0 ∧
    (∀ x y : ℝ, (|Real.sin y| ≤ Real.tan (Real.arccos |(2 : ℝ) / 1 - 1|) * Real.sinh x ↔
      Real.sin y = 0)) ∧
    (∀ y : ℝ, Real.sin y = 0 ↔ ∃ m : ℤ, (m : ℝ) * Real.pi = y) ∧
    (∀ m : ℤ, 1 - Complex.exp (-2 * ((m : ℝ) * Real.pi * Complex.I)) = 0) := by
  have harccos : Real.arccos |(2 : ℝ) / 1 - 1| = 0 := by
    norm_num [Real.arccos_one]
  have htan : Real.tan (Real.arccos |(2 : ℝ) / 1 - 1|) = 0 := by
    rw [harccos, Real.tan_zero]
  refine ⟨harccos, htan, fun x y => ?_, fun y => Real.sin_eq_zero_iff, fun m => ?_⟩
  · rw [htan, zero_mul, abs_nonpos_iff]
  · have hexp_arg : (-2 : ℂ) * ((m : ℝ) * Real.pi * Complex.I) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I, sub_self]

/-- **Complex-Time Mehler Quadratic Exponent Identity & Strict Positivity
(`the accompanying exposition Obstruction C2.3`, eq. `(2.9)` & proof lines 219–223; `verification note accompanying exposition` §2.2):**
for every `σ > 0` and every `τ : ℝ` with `sin τ ≠ 0`:
1. `1 - e^{-2σ} cos(2τ) > 0` and `D = 1 - 2 e^{-2σ} cos(2τ) + e^{-4σ} > 0`,
2. the Gaussian completion-of-squares numerator cancels `D` identically (`the accompanying exposition` line 222),
3. the quadratic `|y|²` blowup coefficient
   `c_{σ, τ} = (e^{-2σ} sin² τ) / (2 * (1 - e^{-2σ} cos(2τ)))` is **strictly positive**,
4. the determinant prefactor `√D / (1 - e^{-2σ} cos(2τ))` is at least `1`, and
5. `y ↦ exp(c_{σ, τ} * y²)` diverges to `+∞` as `y → +∞` (and `|y| → +∞`). -/
theorem complex_mehler_exponent_pos_and_superGaussian_blowup
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : Real.sin τ ≠ 0) :
    0 < 1 - Real.exp (-2 * σ) * Real.cos (2 * τ) ∧
    0 < (Real.exp (-2 * σ) * Real.sin τ ^ 2) /
          (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ))) ∧
    (Real.exp (-2 * σ) * Real.cos τ ^ 2 * (1 - Real.exp (-2 * σ)) ^ 2 -
        (Real.exp (-2 * σ) * Real.cos (2 * τ) - Real.exp (-4 * σ)) *
          (1 - Real.exp (-2 * σ) * Real.cos (2 * τ))) =
      Real.exp (-2 * σ) * Real.sin τ ^ 2 *
        (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ)) ∧
    1 ≤ Real.sqrt (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ)) /
          (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)) ∧
    Tendsto (fun y : ℝ =>
      Real.exp (((Real.exp (-2 * σ) * Real.sin τ ^ 2) /
        (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)))) * y ^ 2)) atTop atTop := by
  have hexp_lt1 : Real.exp (-2 * σ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-2 * σ) := Real.exp_pos _
  have hcos_le1 : Real.cos (2 * τ) ≤ 1 := Real.cos_le_one (2 * τ)
  have hprod_lt1 : Real.exp (-2 * σ) * Real.cos (2 * τ) < 1 := by
    calc
      Real.exp (-2 * σ) * Real.cos (2 * τ)
        ≤ Real.exp (-2 * σ) * 1 := mul_le_mul_of_nonneg_left hcos_le1 hexp_pos.le
      _ = Real.exp (-2 * σ) := mul_one _
      _ < 1 := hexp_lt1
  have hdenom_pos : 0 < 1 - Real.exp (-2 * σ) * Real.cos (2 * τ) := sub_pos.mpr hprod_lt1
  have hsin_pos : 0 < Real.sin τ ^ 2 := sq_pos_of_ne_zero hτ
  have hc_pos : 0 < (Real.exp (-2 * σ) * Real.sin τ ^ 2) /
      (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ))) := by positivity
  have hexp4 : Real.exp (-4 * σ) = Real.exp (-2 * σ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hpyth : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := Real.cos_sq' τ
  have hcos2 : Real.cos (2 * τ) = 1 - 2 * Real.sin τ ^ 2 := by
    rw [Real.cos_two_mul', hpyth]
    ring
  have halg : (Real.exp (-2 * σ) * Real.cos τ ^ 2 * (1 - Real.exp (-2 * σ)) ^ 2 -
      (Real.exp (-2 * σ) * Real.cos (2 * τ) - Real.exp (-4 * σ)) *
        (1 - Real.exp (-2 * σ) * Real.cos (2 * τ))) =
      Real.exp (-2 * σ) * Real.sin τ ^ 2 *
        (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ)) := by
    rw [hexp4, hcos2, hpyth]
    ring
  have hD_ge : (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)) ^ 2 ≤
      1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ) := by
    have hcos2_sq : Real.cos (2 * τ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * τ), sq_nonneg (Real.sin (2 * τ))]
    rw [hexp4]
    nlinarith [sq_nonneg (Real.exp (-2 * σ))]
  have hprefactor : 1 ≤
      Real.sqrt (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ)) /
        (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)) := by
    rw [one_le_div hdenom_pos]
    calc
      1 - Real.exp (-2 * σ) * Real.cos (2 * τ)
        = Real.sqrt ((1 - Real.exp (-2 * σ) * Real.cos (2 * τ)) ^ 2) :=
          (Real.sqrt_sq hdenom_pos.le).symm
      _ ≤ Real.sqrt (1 - 2 * Real.exp (-2 * σ) * Real.cos (2 * τ) + Real.exp (-4 * σ)) :=
          Real.sqrt_le_sqrt hD_ge
  have hblowup : Tendsto (fun y : ℝ =>
      Real.exp (((Real.exp (-2 * σ) * Real.sin τ ^ 2) /
        (2 * (1 - Real.exp (-2 * σ) * Real.cos (2 * τ)))) * y ^ 2)) atTop atTop := by
    have hy2 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact Real.tendsto_exp_atTop.comp (hy2.const_mul_atTop' hc_pos)
  exact ⟨hdenom_pos, hc_pos, halg, hprefactor, hblowup⟩

/-!
## 3. Poincaré–Mehler Bridge from `S^{n-1}(√n)` & Classical Spherical Poisson Integral
to Mehler OU + Arcozzi Spectral Check
(`the accompanying exposition Proposition 5.1` & `verification note accompanying exposition` §2.5)
-/

/-- **Spherical Ricci Curvature `c_n = (n - 2) / n → 1` (`the accompanying exposition Proposition 5.1(1)`,
line 172):**
on `S_n = S^{n-1}(√n)`, `c_n = ((n : ℝ) - 2) / (n : ℝ)` satisfies `0 < c_n < 1` for every `n ≥ 3`,
is monotonically nondecreasing for `n ≥ 1`, and converges to `1` as `n → ∞`. -/
theorem spherical_ricci_curvature_bounds_and_tendsto :
    (∀ n : ℕ, 3 ≤ n → 0 < ((n : ℝ) - 2) / (n : ℝ) ∧ ((n : ℝ) - 2) / (n : ℝ) < 1) ∧
    (∀ n : ℕ, 1 ≤ n → ((n : ℝ) - 2) / (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) - 2) / ((n + 1 : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) - 2) / (n : ℝ)) atTop (nhds 1) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have h2n : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h2n
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn_ne]

/-- **Spherical Heat Eigenvalue & Multiplier Convergence:**
on `S^{n-1}(√n)`, the degree-`k` rescaled spherical Laplacian eigenvalue `k(n - 2 + k) / n`
converges as `n → ∞` to `k`, so the rescaled spherical heat multiplier `exp(-t * (k(n - 2 + k) / n))`
converges to `(exp (-t)) ^ k = exp(-t * k)`, coinciding with the Ornstein-Uhlenbeck heat/Mehler
multiplier `exp(-t * k)` and (at `r = e^{-t}`) with the classical degree-`k` radial harmonic
multiplier `r^k`. -/
theorem spherical_eigenvalue_and_poisson_multiplier_tendsto (k : ℕ) (t : ℝ) :
    (Real.exp (-t)) ^ k = Real.exp (-t * (k : ℝ)) ∧
    Tendsto (fun n : ℕ => (k : ℝ) * ((n : ℝ) - 2 + (k : ℝ)) / (n : ℝ)) atTop (nhds (k : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      Real.exp (-t * ((k : ℝ) * ((n : ℝ) - 2 + (k : ℝ)) / (n : ℝ))) -
        Real.exp (-t * (k : ℝ))) atTop (nhds 0) := by
  have hpow : (Real.exp (-t)) ^ k = Real.exp (-t * (k : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have heig : Tendsto (fun n : ℕ => (k : ℝ) * ((n : ℝ) - 2 + (k : ℝ)) / (n : ℝ))
      atTop (nhds (k : ℝ)) := by
    have hrem : Tendsto (fun n : ℕ => ((k : ℝ) * ((k : ℝ) - 2)) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ => (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 2)) / (n : ℝ))
        atTop (nhds (k : ℝ)) := by
      simpa using tendsto_const_nhds.add hrem
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn_ne]
    ring
  have hexp : Tendsto (fun n : ℕ =>
      Real.exp (-t * ((k : ℝ) * ((n : ℝ) - 2 + (k : ℝ)) / (n : ℝ))))
      atTop (nhds (Real.exp (-t * (k : ℝ)))) :=
    (Real.continuous_exp.tendsto (-t * (k : ℝ))).comp (heig.const_mul (-t))
  refine ⟨hpow, heig, ?_⟩
  simpa using hexp.sub_const (Real.exp (-t * (k : ℝ)))

/-- **Single-Degree Abstract Normed-Space Approximation Lemma:**
for any linear contraction `P_n` acting on an exact eigenmode `Q_n` by `P_n Q_n = e^{-t * k} • Q_n`
(`0 ≤ t`, e.g. classical radial harmonic extension at `r = e^{-t}` on degree-`k` harmonics),
if `‖f_lift n - Q_n‖ ≤ err n`, then `‖P_n (f_lift n) - e^{-t * k} • f_lift n‖ ≤ 2 * err n`
(and tends to `0` whenever `err n → 0`). -/
theorem poisson_harmonic_lift_single_degree_tendsto
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (P_n : ∀ n, E n →ₗ[ℝ] E n) (f_lift Q_k : ∀ n, E n) (err : ℕ → ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hcontr : ∀ n (v : E n), ‖P_n n v‖ ≤ ‖v‖)
    (heig : ∀ n, P_n n (Q_k n) = Real.exp (-t * (k : ℝ)) • Q_k n)
    (herr_le : ∀ n, ‖f_lift n - Q_k n‖ ≤ err n)
    (herr_lim : Tendsto err atTop (nhds 0)) :
    (∀ n, ‖P_n n (f_lift n) - Real.exp (-t * (k : ℝ)) • f_lift n‖ ≤ 2 * err n) ∧
    Tendsto (fun n => ‖P_n n (f_lift n) - Real.exp (-t * (k : ℝ)) • f_lift n‖)
      atTop (nhds 0) := by
  have hexp_le1 : Real.exp (-t * (k : ℝ)) ≤ 1 := by
    have hnonpos : -t * (k : ℝ) ≤ 0 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact Real.exp_le_one_iff.mpr hnonpos
  have hexp_nn : 0 ≤ Real.exp (-t * (k : ℝ)) := (Real.exp_pos _).le
  have hbound : ∀ n, ‖P_n n (f_lift n) - Real.exp (-t * (k : ℝ)) • f_lift n‖ ≤ 2 * err n := by
    intro n
    have hdecomp : P_n n (f_lift n) - Real.exp (-t * (k : ℝ)) • f_lift n =
        P_n n (f_lift n - Q_k n) - Real.exp (-t * (k : ℝ)) • (f_lift n - Q_k n) := by
      rw [map_sub, smul_sub, heig n]
      abel
    rw [hdecomp]
    calc
      ‖P_n n (f_lift n - Q_k n) - Real.exp (-t * (k : ℝ)) • (f_lift n - Q_k n)‖
        ≤ ‖P_n n (f_lift n - Q_k n)‖ + ‖Real.exp (-t * (k : ℝ)) • (f_lift n - Q_k n)‖ :=
          norm_sub_le _ _
      _ ≤ ‖f_lift n - Q_k n‖ + Real.exp (-t * (k : ℝ)) * ‖f_lift n - Q_k n‖ := by
          rw [norm_smul, Real.norm_of_nonneg hexp_nn]
          exact add_le_add (hcontr n _) le_rfl
      _ ≤ ‖f_lift n - Q_k n‖ + 1 * ‖f_lift n - Q_k n‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg _))
      _ = 2 * ‖f_lift n - Q_k n‖ := by ring
      _ ≤ 2 * err n := mul_le_mul_of_nonneg_left (herr_le n) (by norm_num)
  refine ⟨hbound, squeeze_zero (fun n => norm_nonneg _) hbound ?_⟩
  simpa using herr_lim.const_mul 2

private lemma tendsto_finset_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (err : ι → ℕ → ℝ) (h : ∀ k ∈ s, Tendsto (err k) atTop (nhds 0)) :
    Tendsto (fun n => ∑ k ∈ s, err k n) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      simpa using h1.add h2

/-- **Finite Hermite-Chaos Polynomial Harmonic-Lift `L^p` Convergence
(`the accompanying exposition Proposition 5.1(2)`, eq. `(5.1)`, lines 174 & 177):**
summing `poisson_harmonic_lift_single_degree_tendsto` over all chaos degrees `0 ≤ k ≤ K`
proves `‖P_n (∑_{k=0}^K f_{k, n}) - ∑_{k=0}^K e^{-t k} • f_{k, n}‖ ≤ 2 * ∑_{k=0}^K err_{k, n} → 0`
as `n → ∞`. -/
theorem poisson_harmonic_lift_chaos_sum_tendsto
    {E : ℕ → Type*} [∀ n, SeminormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (P_n : ∀ n, E n →ₗ[ℝ] E n) (f_k Q_k : ℕ → ∀ n, E n) (err : ℕ → ℕ → ℝ)
    (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hcontr : ∀ n (v : E n), ‖P_n n v‖ ≤ ‖v‖)
    (heig : ∀ k ∈ Finset.range (K + 1), ∀ n,
      P_n n (Q_k k n) = Real.exp (-t * (k : ℝ)) • Q_k k n)
    (herr_le : ∀ k ∈ Finset.range (K + 1), ∀ n, ‖f_k k n - Q_k k n‖ ≤ err k n)
    (herr_lim : ∀ k ∈ Finset.range (K + 1), Tendsto (err k) atTop (nhds 0)) :
    (∀ n, ‖P_n n (∑ k ∈ Finset.range (K + 1), f_k k n) -
        ∑ k ∈ Finset.range (K + 1), Real.exp (-t * (k : ℝ)) • f_k k n‖ ≤
      2 * ∑ k ∈ Finset.range (K + 1), err k n) ∧
    Tendsto (fun n => ‖P_n n (∑ k ∈ Finset.range (K + 1), f_k k n) -
        ∑ k ∈ Finset.range (K + 1), Real.exp (-t * (k : ℝ)) • f_k k n‖)
      atTop (nhds 0) := by
  have hbound : ∀ n, ‖P_n n (∑ k ∈ Finset.range (K + 1), f_k k n) -
      ∑ k ∈ Finset.range (K + 1), Real.exp (-t * (k : ℝ)) • f_k k n‖ ≤
      2 * ∑ k ∈ Finset.range (K + 1), err k n := by
    intro n
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    exact (poisson_harmonic_lift_single_degree_tendsto P_n (f_k k) (Q_k k) (err k)
      k ht hcontr (heig k hk) (herr_le k hk) (herr_lim k hk)).1 n
  refine ⟨hbound, squeeze_zero (fun n => norm_nonneg _) hbound ?_⟩
  have hsum_lim : Tendsto (fun n => ∑ k ∈ Finset.range (K + 1), err k n) atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.range (K + 1)) err herr_lim
  simpa using hsum_lim.const_mul 2

/-- **Gauss–Weingarten Shape-Operator Hilbert–Schmidt Remainder `O(1 / n) → 0`
(`verification note accompanying exposition` §2.5(2), line 102):**
on `S_n = S^{n-1}(√n)` (`dim T_w S_n = n - 1`), the squared Hilbert–Schmidt norm of the normal
shape-operator term `(⟪x, ∇g(x)⟫ / n) I_{T_w S_n}` across an orthonormal `(n - 1)`-frame equals
`((n - 1) / n²) * ⟪x, ∇g(x)⟫² ≤ ⟪x, ∇g(x)⟫² / n`, converging to `0` as `n → ∞`. -/
theorem gauss_weingarten_shape_operator_hs_sq_eq_and_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x grad_g : E) :
    (∀ n : ℕ, 1 ≤ n →
      (∑ _i : Fin (n - 1), (inner ℝ x grad_g / (n : ℝ)) ^ 2) =
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (inner ℝ x grad_g) ^ 2 ∧
      (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (inner ℝ x grad_g) ^ 2 ≤
        (inner ℝ x grad_g) ^ 2 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ => (((n : ℝ) - 1) / (n : ℝ) ^ 2) * (inner ℝ x grad_g) ^ 2)
      atTop (nhds 0) := by
  set s : ℝ := inner ℝ x grad_g
  refine ⟨fun n hn => ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hsum : (∑ _i : Fin (n - 1), (s / (n : ℝ)) ^ 2) =
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_one, div_pow]
      ring
    have hle : (((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2 ≤ s ^ 2 / (n : ℝ) := by
      have hfrac : ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        nlinarith
      calc
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2
          ≤ (1 / (n : ℝ)) * s ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg s)
        _ = s ^ 2 / (n : ℝ) := one_div_mul_eq_div (n : ℝ) (s ^ 2)
    exact ⟨hsum, hle⟩
  · have hbound_lim : Tendsto (fun n : ℕ => s ^ 2 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsub : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hfrac : ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        nlinarith
      calc
        (((n : ℝ) - 1) / (n : ℝ) ^ 2) * s ^ 2
          ≤ (1 / (n : ℝ)) * s ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg s)
        _ = s ^ 2 / (n : ℝ) := one_div_mul_eq_div (n : ℝ) (s ^ 2)

/-- **Arithmetic Comparison for the Degree-`1` Ball-Riesz Multiplier (`Arcozzi 1998`, eq. `(36)`, p. 214):**
1. At degree `k = 1`, Arcozzi's radial/ball Riesz multiplier `((n - 2 + k) / k)^{1/2}`
   (`Ark. Mat.` 36 (1998), eq. (36), p. 214) equals `√(n - 1)`,
2. Elementary arithmetic gives `2 * √2 + 1 < √(n - 1)` for every `n ≥ 16` (while `√(15 - 1) < 2 * √2 + 1`
   at `n = 15`, comparing `√(n - 1)` with the `2√2 + 1` prefactor of Arcozzi's Theorem 1, p. 202),
3. Rescaling by `1 / √n` on `S_n = S^{n-1}(√n)` (`1 ≤ n`) yields
   `√(n - 1) / √n = √((n - 1) / n) < 1` with limit `1` as `n → ∞`. -/
theorem arcozzi_ball_riesz_degree_one_spectral_check :
    (∀ (n k : ℕ), k = 1 →
      Real.sqrt ((k : ℝ) * ((n : ℝ) - 2 + (k : ℝ))) / (k : ℝ) = Real.sqrt ((n : ℝ) - 1)) ∧
    (∀ n : ℕ, 16 ≤ n → 2 * Real.sqrt 2 + 1 < Real.sqrt ((n : ℝ) - 1)) ∧
    Real.sqrt ((15 : ℝ) - 1) < 2 * Real.sqrt 2 + 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      Real.sqrt ((n : ℝ) - 1) / Real.sqrt (n : ℝ) = Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) ∧
      Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) < 1) ∧
    Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) atTop (nhds 1) := by
  refine ⟨fun n k hk => ?_, fun n hn => ?_, ?_, fun n hn => ?_,
    ou_hermite_chaos_L2_norms_and_limits.2.2.2.1⟩
  · subst hk
    push_cast
    rw [one_mul, div_one]
    congr 1
    ring
  · have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4sqrt2 : 4 * Real.sqrt 2 < 6 := by
      have hsq : (4 * Real.sqrt 2) ^ 2 < (6 : ℝ) ^ 2 := by
        calc
          (4 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 := by ring
          _ = 32 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          _ < 36 := by norm_num
          _ = (6 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hlhs_sq : (2 * Real.sqrt 2 + 1) ^ 2 < (n : ℝ) - 1 := by
      have hexp : (2 * Real.sqrt 2 + 1) ^ 2 = 9 + 4 * Real.sqrt 2 := by
        calc
          (2 * Real.sqrt 2 + 1) ^ 2 = 4 * Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 1 := by ring
          _ = 9 + 4 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      linarith
    have hrhs_sq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 :=
      Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) - 1), Real.sqrt_nonneg 2]
  · have h5 : (5 : ℝ) < 4 * Real.sqrt 2 := by
      have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
        calc
          (5 : ℝ) ^ 2 = 25 := by norm_num
          _ < 32 := by norm_num
          _ = 16 * Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          _ = (4 * Real.sqrt 2) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg 2]
    have hsq14 : Real.sqrt ((15 : ℝ) - 1) ^ 2 < (2 * Real.sqrt 2 + 1) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have hexp : (2 * Real.sqrt 2 + 1) ^ 2 = 9 + 4 * Real.sqrt 2 := by
        calc
          (2 * Real.sqrt 2 + 1) ^ 2 = 4 * Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 1 := by ring
          _ = 9 + 4 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      linarith
    nlinarith [Real.sqrt_nonneg ((15 : ℝ) - 1), Real.sqrt_nonneg 2]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub_nn : 0 ≤ (n : ℝ) - 1 := by linarith
    have hn_pos : 0 < (n : ℝ) := by linarith
    refine ⟨(Real.sqrt_div hsub_nn (n : ℝ)).symm, ?_⟩
    have hlt1 : ((n : ℝ) - 1) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    calc
      Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg hsub_nn hn_pos.le) hlt1
      _ = 1 := Real.sqrt_one

end RieszHessianBounds
