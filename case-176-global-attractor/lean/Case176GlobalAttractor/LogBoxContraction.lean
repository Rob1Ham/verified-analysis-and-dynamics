/-
# Log-Box Contraction Principle & Certified Off-Segment Global Asymptotic Stability

This module establishes:
1. **Universal Simplex-Difference Structure of Third-Order Rational Log-Jacobians:**
   For any positive third-order rational map `F(z) = (α + ∑ a_j z_j) / (A + ∑ b_j z_j)`,
   its logarithmic conjugate `T_log = log ∘ T ∘ exp` on `ℝ³` is everywhere differentiable with
   companion Jacobian whose bottom row has entries `p_j(e^u) - q_j(e^u)`, where `p, q` lie in the
   sub-probability simplex (`p_j ≥ 0, ∑ p_j ≤ 1`, `q_j ≥ 0, ∑ q_j ≤ 1`), giving the universal
   `ℓ_1` row bound `∑ |p_j - q_j| ≤ 2`.
2. **Eventual Convex Log-Box Contraction Principle (without forward box invariance):**
   For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` with equilibrium `(x̄, x̄, x̄)` and compact box
   `[L, U]³` (`0 < L < x̄ < U`), if every positive orbit eventually enters and stays in `[L, U]³`
   and `(T^[m])_log` satisfies `sup_{u ∈ [ln L, ln U]³} ‖D(T^[m])_log(u)‖_{∞, w} ≤ κ < 1` for
   positive weights `w_i > 0` (**without** requiring `T([L, U]³) ⊆ [L, U]³` on off-orbit corners),
   then `(x̄, x̄, x̄)` is globally asymptotically stable on `(0, ∞)³` with asymptotic geometric
   rate `κ^{1/m}` and is Lyapunov stable.
3. **Three-Step Bernstein `(2, 2)` Tail-Box Tightening & Integer-Scaled `D(T^6)_log` Certifier:**
   Purely rational/integer kernel-decidable (`decide +kernel`, zero `native_decide`) machinery
   proving unconditional global asymptotic stability of Equation #176 across all four explicit
   off-segment / `β > 1` benchmarks:
   * `(α, β, C) = (2, 6/5, 1)` (`x̄ = (11 + √521) / 20`, `κ = 29/50 = 0.58`),
   * `(α, β, C) = (1, 3/2, 1)` (`x̄ = (5 + √57) / 8`, `κ = 17/25 = 0.68`),
   * `(α, β, C) = (5, 3/2, 1)` (`x̄ = (5 + √185) / 8`, `κ = 19/25 = 0.76`),
   * `(α, β, C) = (2, 2, 2)` (`x̄ = (3 + √33) / 6`, `κ = 41/50 = 0.82`).
-/
import Case176GlobalAttractor.AbsorbingBox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace Case176GlobalAttractor

open Filter Set
open scoped Topology BigOperators

/-! ## 1. Weighted `ℓ_∞` Norm on `Fin 3 → ℝ` & Logarithmic Bi-Lipschitz Estimates -/

/-- Weighted `ℓ_∞` norm `max_{i ∈ {0, 1, 2}} |u i| / w i` on `Fin 3 → ℝ`. -/
def wInfNorm (w u : Fin 3 → ℝ) : ℝ :=
  max (max (|u 0| / w 0) (|u 1| / w 1)) (|u 2| / w 2)

theorem wInfNorm_nonneg {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (u : Fin 3 → ℝ) :
    0 ≤ wInfNorm w u := by
  have h0 : 0 ≤ |u 2| / w 2 := div_nonneg (abs_nonneg _) (hw 2).le
  exact h0.trans (le_max_right _ _)

theorem div_le_wInfNorm (w u : Fin 3 → ℝ) (i : Fin 3) :
    |u i| / w i ≤ wInfNorm w u := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem abs_le_mul_wInfNorm {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (u : Fin 3 → ℝ) (i : Fin 3) :
    |u i| ≤ w i * wInfNorm w u := by
  have h := div_le_wInfNorm w u i
  rwa [div_le_iff₀ (hw i), mul_comm] at h

theorem wInfNorm_le_iff (w u : Fin 3 → ℝ) (B : ℝ) :
    wInfNorm w u ≤ B ↔ ∀ i : Fin 3, |u i| / w i ≤ B := by
  constructor
  · intro h i
    exact (div_le_wInfNorm w u i).trans h
  · intro h
    exact max_le (max_le (h 0) (h 1)) (h 2)

/-- Elementary upper Lipschitz bound for `exp` on `(-∞, ln U]`:
for `0 < x ≤ U` and `0 < y ≤ U`, `|x - y| ≤ U * |log x - log y|`. -/
theorem abs_sub_le_mul_abs_log_sub {U x y : ℝ}
    (hx0 : 0 < x) (hxU : x ≤ U) (hy0 : 0 < y) (hyU : y ≤ U) :
    |x - y| ≤ U * |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    have hexp := Real.add_one_le_exp (Real.log x - Real.log y)
    rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0, le_div_iff₀ hy0] at hexp
    have hdiff : y - x ≤ y * (Real.log y - Real.log x) := by nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith
  · have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
    have hexp := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hy0, Real.exp_log hx0, le_div_iff₀ hx0] at hexp
    have hdiff : x - y ≤ x * (Real.log x - Real.log y) := by nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- Elementary upper Lipschitz bound for `log` on `[L, ∞)`:
for `0 < L ≤ x` and `L ≤ y`, `|log x - log y| ≤ |x - y| / L`. -/
theorem abs_log_sub_le_div_abs_sub {L x y : ℝ}
    (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / L := by
  have hx0 : 0 < x := lt_of_lt_of_le hL hx
  have hy0 : 0 < y := lt_of_lt_of_le hL hy
  rcases le_total x y with hxy | hyx
  · have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    have hexp := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hy0, Real.exp_log hx0, le_div_iff₀ hx0] at hexp
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), le_div_iff₀ hL]
    nlinarith
  · have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
    have hexp := Real.add_one_le_exp (Real.log x - Real.log y)
    rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0, le_div_iff₀ hy0] at hexp
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hL]
    nlinarith

/-! ## 2. Universal Simplex-Difference Structure of Third-Order Rational Log-Jacobians -/

/-- Coordinate projection `(Fin 3 → ℝ) →L[ℝ] ℝ` with concrete scalar and domain types. -/
abbrev projCLM (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

/-- Continuous linear functional `h ↦ ∑ j : Fin 3, r j * h j` represented by row vector `r`. -/
def rowCLM (r : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 3, r j • projCLM j

@[simp]
theorem rowCLM_apply (r h : Fin 3 → ℝ) :
    rowCLM r h = ∑ j : Fin 3, r j * h j := by
  simp [rowCLM, smul_eq_mul]

theorem rowCLM_single (r : Fin 3 → ℝ) (j : Fin 3) :
    rowCLM r (Pi.single j 1) = r j := by
  rw [rowCLM_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

theorem hasFDerivAt_exp_coord (j : Fin 3) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (y j))
      (Real.exp (u j) • projCLM j) u := by
  have h1 : HasFDerivAt (projCLM j) (projCLM j) u := (projCLM j).hasFDerivAt
  have h2 : HasDerivAt Real.exp (Real.exp (projCLM j u)) (projCLM j u) :=
    Real.hasDerivAt_exp (u j)
  exact h2.comp_hasFDerivAt u h1

theorem pos_linear_form_of_pos {c₀ : ℝ} {c : Fin 3 → ℝ}
    (hc₀ : 0 ≤ c₀) (hc : ∀ j, 0 ≤ c j) (hsum : 0 < c₀ + c 0 + c 1 + c 2)
    {z : Fin 3 → ℝ} (hz : ∀ j, 0 < z j) :
    0 < c₀ + c 0 * z 0 + c 1 * z 1 + c 2 * z 2 := by
  let m := min (min (z 0) (z 1)) (min (z 2) 1)
  have hm_pos : 0 < m := lt_min (lt_min (hz 0) (hz 1)) (lt_min (hz 2) zero_lt_one)
  have hm0 : m ≤ z 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ z 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : m ≤ z 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_one : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have t0 : m * c₀ ≤ c₀ := by nlinarith [hc₀]
  have t1 : m * c 0 ≤ c 0 * z 0 := by nlinarith [hc 0]
  have t2 : m * c 1 ≤ c 1 * z 1 := by nlinarith [hc 1]
  have t3 : m * c 2 ≤ c 2 * z 2 := by nlinarith [hc 2]
  have hlow : m * (c₀ + c 0 + c 1 + c 2) ≤ c₀ + c 0 * z 0 + c 1 * z 1 + c 2 * z 2 := by linarith
  exact lt_of_lt_of_le (mul_pos hm_pos hsum) hlow

theorem hasFDerivAt_affine_exp (c₀ : ℝ) (c : Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt
      (fun y : Fin 3 → ℝ => c₀ + c 0 * Real.exp (y 0) + c 1 * Real.exp (y 1) + c 2 * Real.exp (y 2))
      (rowCLM fun j => c j * Real.exp (u j)) u := by
  have e0 := (hasFDerivAt_exp_coord 0 u).const_mul (c 0)
  have e1 := (hasFDerivAt_exp_coord 1 u).const_mul (c 1)
  have e2 := (hasFDerivAt_exp_coord 2 u).const_mul (c 2)
  have hc := (((hasFDerivAt_const (c₀ : ℝ) u).add e0).add e1).add e2
  refine hc.congr_fderiv ?_
  ext h
  simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]
  ring

/-- **Universal Simplex-Difference Companion Log-Jacobian Theorem:**
For any nonnegative rational step `F(z) = (α + ∑ a_j z_j) / (A + ∑ b_j z_j)` with positive
total numerator and denominator coefficient sums, `T_log(u) = (u_1, u_2, log F(e^u))` has explicit
Fréchet derivative at every `u : Fin 3 → ℝ` whose bottom row is `p - q` with `p, q` in the
sub-probability simplex and `∑ |p_j - q_j| ≤ 2`. -/
theorem rational_companion_log_jacobian_simplex_core
    (α : ℝ) (a : Fin 3 → ℝ) (A : ℝ) (b : Fin 3 → ℝ)
    (hα : 0 ≤ α) (ha : ∀ j, 0 ≤ a j) (ha_sum : 0 < α + a 0 + a 1 + a 2)
    (hA : 0 ≤ A) (hb : ∀ j, 0 ≤ b j) (hb_sum : 0 < A + b 0 + b 1 + b 2)
    (u : Fin 3 → ℝ) :
    let z : Fin 3 → ℝ := fun j => Real.exp (u j)
    let Num : ℝ := α + a 0 * z 0 + a 1 * z 1 + a 2 * z 2
    let Den : ℝ := A + b 0 * z 0 + b 1 * z 1 + b 2 * z 2
    let p : Fin 3 → ℝ := fun j => a j * z j / Num
    let q : Fin 3 → ℝ := fun j => b j * z j / Den
    let T_log : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
      ![y 1, y 2,
        Real.log ((α + a 0 * Real.exp (y 0) + a 1 * Real.exp (y 1) + a 2 * Real.exp (y 2)) /
          (A + b 0 * Real.exp (y 0) + b 1 * Real.exp (y 1) + b 2 * Real.exp (y 2)))]
    DifferentiableAt ℝ T_log u ∧
      (∀ j : Fin 3, (fderiv ℝ (fun y => T_log y 2) u) (Pi.single j 1) = p j - q j) ∧
      (∀ j : Fin 3, 0 ≤ p j) ∧ (∑ j : Fin 3, p j ≤ 1) ∧
      (∀ j : Fin 3, 0 ≤ q j) ∧ (∑ j : Fin 3, q j ≤ 1) ∧
      (∑ j : Fin 3, |p j - q j| ≤ 2) := by
  intro z Num Den p q T_log
  have hz : ∀ j, 0 < z j := fun j => Real.exp_pos (u j)
  have hNum : 0 < Num := pos_linear_form_of_pos hα ha ha_sum hz
  have hDen : 0 < Den := pos_linear_form_of_pos hA hb hb_sum hz
  have hdNum := hasFDerivAt_affine_exp α a u
  have hdDen := hasFDerivAt_affine_exp A b u
  have hlogNum : HasFDerivAt
      (fun y : Fin 3 → ℝ =>
        Real.log (α + a 0 * Real.exp (y 0) + a 1 * Real.exp (y 1) + a 2 * Real.exp (y 2)))
      (Num⁻¹ • rowCLM fun j => a j * z j) u :=
    hdNum.log hNum.ne'
  have hlogDen : HasFDerivAt
      (fun y : Fin 3 → ℝ =>
        Real.log (A + b 0 * Real.exp (y 0) + b 1 * Real.exp (y 1) + b 2 * Real.exp (y 2)))
      (Den⁻¹ • rowCLM fun j => b j * z j) u :=
    hdDen.log hDen.ne'
  have hEqFun : (fun y => T_log y 2) =
      fun y : Fin 3 → ℝ =>
        Real.log (α + a 0 * Real.exp (y 0) + a 1 * Real.exp (y 1) + a 2 * Real.exp (y 2)) -
        Real.log (A + b 0 * Real.exp (y 0) + b 1 * Real.exp (y 1) + b 2 * Real.exp (y 2)) := by
    ext y
    have hy : ∀ j, 0 < Real.exp (y j) := fun j => Real.exp_pos (y j)
    have hNy := pos_linear_form_of_pos hα ha ha_sum hy
    have hDy := pos_linear_form_of_pos hA hb hb_sum hy
    dsimp [T_log]
    exact Real.log_div hNy.ne' hDy.ne'
  have hrow2 : HasFDerivAt (fun y => T_log y 2) (rowCLM fun j => p j - q j) u := by
    rw [hEqFun]
    refine (hlogNum.sub hlogDen).congr_fderiv ?_
    ext h
    simp [rowCLM_apply, Fin.sum_univ_three, p, q, div_eq_inv_mul]
    ring
  have hrow0 : HasFDerivAt (fun y => T_log y 0) (projCLM 1) u := by
    change HasFDerivAt (projCLM 1) (projCLM 1) u
    exact (projCLM 1).hasFDerivAt
  have hrow1 : HasFDerivAt (fun y => T_log y 1) (projCLM 2) u := by
    change HasFDerivAt (projCLM 2) (projCLM 2) u
    exact (projCLM 2).hasFDerivAt
  have hTlog : HasFDerivAt T_log
      (ContinuousLinearMap.pi ![projCLM 1, projCLM 2,
        rowCLM fun j => p j - q j]) u := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hrow0
    · exact hrow1
    · exact hrow2
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j => div_nonneg (mul_nonneg (ha j) (hz j).le) hNum.le
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j => div_nonneg (mul_nonneg (hb j) (hz j).le) hDen.le
  have hp_sum : ∑ j : Fin 3, p j ≤ 1 := by
    rw [Fin.sum_univ_three]
    dsimp [p]
    rw [← add_div, ← add_div, div_le_one hNum]
    dsimp [Num]
    linarith
  have hq_sum : ∑ j : Fin 3, q j ≤ 1 := by
    rw [Fin.sum_univ_three]
    dsimp [q]
    rw [← add_div, ← add_div, div_le_one hDen]
    dsimp [Den]
    linarith
  have hl1 : ∑ j : Fin 3, |p j - q j| ≤ 2 := by
    calc
      ∑ j : Fin 3, |p j - q j| ≤ ∑ j : Fin 3, (p j + q j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          |p j - q j| ≤ |p j| + |q j| := abs_sub _ _
          _ = p j + q j := by rw [abs_of_nonneg (hp_nonneg j), abs_of_nonneg (hq_nonneg j)]
      _ = (∑ j : Fin 3, p j) + (∑ j : Fin 3, q j) := Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add hp_sum hq_sum
      _ = 2 := by norm_num
  refine ⟨hTlog.differentiableAt, fun j => ?_, hp_nonneg, hp_sum, hq_nonneg, hq_sum, hl1⟩
  rw [hrow2.fderiv, rowCLM_single]

/-! ## 3. Eventual Convex Log-Box Contraction Principle (`Lemma 2.1`) -/

theorem isOpen_pos_octant : IsOpen {z : Fin 3 → ℝ | ∀ i : Fin 3, 0 < z i} := by
  have hEq : {z : Fin 3 → ℝ | ∀ i : Fin 3, 0 < z i} =
      ⋂ i : Fin 3, (fun z : Fin 3 → ℝ => z i) ⁻¹' Ioi (0 : ℝ) := by
    ext z; simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

theorem iterate_pos_octant {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i) :
    ∀ (n : ℕ) (z : Fin 3 → ℝ), (∀ i, 0 < z i) → ∀ i, 0 < (T^[n] z) i := by
  intro n
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    exact hpos _ (ih z hz)

theorem iterate_fixed {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {zbar : Fin 3 → ℝ}
    (heq : T zbar = zbar) (n : ℕ) : T^[n] zbar = zbar :=
  Function.IsFixedPt.iterate heq n

theorem continuousOn_iterate_pos_octant {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hcont : ContinuousOn T {z | ∀ i, 0 < z i}) (j : ℕ) :
    ContinuousOn (T^[j]) {z | ∀ i, 0 < z i} := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    have hEq : T^[j + 1] = T ∘ T^[j] := Function.iterate_succ' T j
    rw [hEq]
    exact hcont.comp ih fun z hz => iterate_pos_octant hpos j z hz

/-- **Eventual Convex Log-Box Contraction Principle — Weighted Log-Lipschitz Form:**
If every positive orbit eventually enters `[L, U]³` and `(T^[m])_log` is `κ`-Lipschitz (`κ < 1`)
in `wInfNorm w` on `[ln L, ln U]³`, then `(x̄, x̄, x̄)` is globally attracting at geometric rate
`κ^{1/m}` and Lyapunov stable on `(0, ∞)³`. -/
theorem eventual_log_box_lipschitz_gas
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {xbar L U κ : ℝ} {m : ℕ} {w : Fin 3 → ℝ}
    (hL : 0 < L) (hLx : L < xbar) (hxU : xbar < U)
    (hm : 1 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hw : ∀ i, 0 < w i)
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hcont : ContinuousOn T {z | ∀ i, 0 < z i})
    (heq : T (fun _ => xbar) = fun _ => xbar)
    (habsorb : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3, L ≤ (T^[n] z₀) i ∧ (T^[n] z₀) i ≤ U)
    (hlip : ∀ u v : Fin 3 → ℝ,
      (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      (∀ i, Real.log L ≤ v i ∧ v i ≤ Real.log U) →
      ∀ i : Fin 3,
        |Real.log ((T^[m] (fun j => Real.exp (u j))) i) -
            Real.log ((T^[m] (fun j => Real.exp (v j))) i)| / w i ≤
          κ * wInfNorm w (u - v)) :
    (∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      Tendsto (fun n => T^[n] z₀) atTop (𝓝 (fun _ => xbar)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ i : Fin 3,
        |(T^[n] z₀) i - xbar| ≤ C₀ * (κ ^ ((1 : ℝ) / (m : ℝ))) ^ n) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      (∀ i, |z₀ i - xbar| < δ) → ∀ n : ℕ, ∀ i : Fin 3, |(T^[n] z₀) i - xbar| < ε) := by
  have hxbar : 0 < xbar := lt_trans hL hLx
  have hU : 0 < U := lt_trans hxbar hxU
  let zbar : Fin 3 → ℝ := fun _ => xbar
  let ubar : Fin 3 → ℝ := fun _ => Real.log xbar
  have hubar_box : ∀ i : Fin 3, Real.log L ≤ ubar i ∧ ubar i ≤ Real.log U :=
    fun _ => ⟨Real.log_le_log hL hLx.le, Real.log_le_log hxbar hxU.le⟩
  have hexp_ubar : (fun j : Fin 3 => Real.exp (ubar j)) = zbar := by
    ext j; exact Real.exp_log hxbar
  obtain ⟨w_min, hw_min_def⟩ : ∃ w_min, w_min = min (min (w 0) (w 1)) (w 2) := ⟨_, rfl⟩
  obtain ⟨w_max, hw_max_def⟩ : ∃ w_max, w_max = max (max (w 0) (w 1)) (w 2) := ⟨_, rfl⟩
  have hw_min_pos : 0 < w_min := by
    rw [hw_min_def]; exact lt_min (lt_min (hw 0) (hw 1)) (hw 2)
  have hw_max_pos : 0 < w_max := by
    rw [hw_max_def]; exact (hw 2).trans_le (le_max_right _ _)
  have hw_le_max : ∀ i : Fin 3, w i ≤ w_max := by
    intro i; rw [hw_max_def]; fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hw_min_le : ∀ i : Fin 3, w_min ≤ w i := by
    intro i; rw [hw_min_def]; fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  -- Step contraction in log-coordinates for any vector inside `[ln L, ln U]³`
  have hstep_log : ∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      wInfNorm w ((fun i => Real.log ((T^[m] (fun j => Real.exp (u j))) i)) - ubar) ≤
        κ * wInfNorm w (u - ubar) := by
    intro u hu
    rw [wInfNorm_le_iff]
    intro i
    have h1 := hlip u ubar hu hubar_box i
    rw [hexp_ubar, iterate_fixed heq m] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · -- Part 1: Global attractivity & geometric convergence rate `κ^{1/m}`
    intro z₀ hz₀
    obtain ⟨N₀, hN₀⟩ := habsorb z₀ hz₀
    let u : ℕ → Fin 3 → ℝ := fun n i => Real.log ((T^[n] z₀) i)
    have hu_box : ∀ n ≥ N₀, ∀ i, Real.log L ≤ u n i ∧ u n i ≤ Real.log U := by
      intro n hn i
      obtain ⟨h1, h2⟩ := hN₀ n hn i
      exact ⟨Real.log_le_log hL h1, Real.log_le_log (lt_of_lt_of_le hL h1) h2⟩
    have hexp_u : ∀ n, (fun j => Real.exp (u n j)) = T^[n] z₀ := by
      intro n; ext j
      exact Real.exp_log (iterate_pos_octant hpos n z₀ hz₀ j)
    have hrec_log : ∀ n ≥ N₀, wInfNorm w (u (n + m) - ubar) ≤ κ * wInfNorm w (u n - ubar) := by
      intro n hn
      have h1 := hstep_log (u n) (hu_box n hn)
      have hiter : T^[m] (fun j => Real.exp (u n j)) = T^[n + m] z₀ := by
        rw [hexp_u n, ← Function.iterate_add_apply, add_comm]
      simpa [u, hiter] using h1
    have hind_log : ∀ (q r : ℕ),
        wInfNorm w (u (N₀ + r + q * m) - ubar) ≤ κ ^ q * wInfNorm w (u (N₀ + r) - ubar) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        have hidx : N₀ + r + (q + 1) * m = (N₀ + r + q * m) + m := by ring
        rw [hidx]
        calc
          wInfNorm w (u ((N₀ + r + q * m) + m) - ubar)
            ≤ κ * wInfNorm w (u (N₀ + r + q * m) - ubar) := hrec_log _ (by omega)
          _ ≤ κ * (κ ^ q * wInfNorm w (u (N₀ + r) - ubar)) :=
              mul_le_mul_of_nonneg_left ih hκ0
          _ = κ ^ (q + 1) * wInfNorm w (u (N₀ + r) - ubar) := by ring
    let M_box : ℝ := (Real.log U - Real.log L) / w_min
    have hM_nonneg : 0 ≤ M_box :=
      div_nonneg (sub_nonneg.mpr (Real.log_le_log hL (lt_trans hLx hxU).le)) hw_min_pos.le
    have hu_bound_box : ∀ n ≥ N₀, wInfNorm w (u n - ubar) ≤ M_box := by
      intro n hn
      rw [wInfNorm_le_iff]
      intro i
      obtain ⟨h1, h2⟩ := hu_box n hn i
      obtain ⟨b1, b2⟩ := hubar_box i
      have habs : |u n i - ubar i| ≤ Real.log U - Real.log L :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        |u n i - ubar i| / w i ≤ (Real.log U - Real.log L) / w i :=
          div_le_div_of_nonneg_right habs (hw i).le
        _ ≤ (Real.log U - Real.log L) / w_min :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.log_le_log hL (lt_trans hLx hxU).le))
            hw_min_pos (hw_min_le i)
    -- Bound for `n ≥ N₀ + m`
    let ρ : ℝ := κ ^ ((1 : ℝ) / (m : ℝ))
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hκ0 _
    have hρ_lt1 : ρ < 1 := by
      rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
      · rw [show ρ = (0 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) from rfl,
          Real.zero_rpow (one_div_ne_zero hm_pos_real.ne')]
        exact zero_lt_one
      · exact Real.rpow_lt_one hκ0 hκ1 (by positivity)
    -- Establish `∃ C₀ ≥ 0, ∀ n ≥ N₀ + m, ∀ i, |(T^[n] z₀) i - xbar| ≤ C₀ * ρ ^ n`
    have hrate : ∃ C₀ ≥ 0, ∀ n ≥ N₀ + m, ∀ i : Fin 3,
        |(T^[n] z₀) i - xbar| ≤ C₀ * ρ ^ n := by
      rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
      · refine ⟨0, le_rfl, fun n hn i => ?_⟩
        let q := (n - N₀) / m
        let r := (n - N₀) % m
        have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have hdecomp : n = N₀ + r + q * m := by
          have hdm : m * q + r = n - N₀ := Nat.div_add_mod (n - N₀) m
          calc
            n = N₀ + (n - N₀) := (Nat.add_sub_of_le (by omega)).symm
            _ = N₀ + (m * q + r) := by rw [hdm]
            _ = N₀ + r + q * m := by ring
        have hzero_norm : wInfNorm w (u n - ubar) ≤ 0 := by
          rw [hdecomp]
          have h1 := hind_log q r
          have h0q : (0 : ℝ) ^ q = 0 := zero_pow (by omega)
          rw [h0q, zero_mul] at h1
          exact h1
        have hu_eq : u n i = ubar i := by
          have hle := abs_le_mul_wInfNorm hw (u n - ubar) i
          have : |u n i - ubar i| ≤ 0 := hle.trans (mul_nonpos_of_nonneg_of_nonpos (hw i).le hzero_norm)
          have : u n i - ubar i = 0 := abs_nonpos_iff.mp this
          linarith
        have hz_eq : (T^[n] z₀) i = xbar := by
          have := congrArg Real.exp hu_eq
          simpa [u, ubar, Real.exp_log (iterate_pos_octant hpos n z₀ hz₀ i),
            Real.exp_log hxbar] using this
        simp [hz_eq]
      · have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hκ_pos _
        have hρm : ρ ^ m = κ := by
          dsimp [ρ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0]
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos_real.ne'
          have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_ne
          rw [this, Real.rpow_one]
        let C₀ := U * w_max * M_box * (ρ ^ (N₀ + m))⁻¹
        have hC₀_nonneg : 0 ≤ C₀ := by positivity
        refine ⟨C₀, hC₀_nonneg, fun n hn i => ?_⟩
        let q := (n - N₀) / m
        let r := (n - N₀) % m
        have hr_lt : r < m := Nat.mod_lt _ hm
        have hdecomp : n = N₀ + r + q * m := by
          have hdm : m * q + r = n - N₀ := Nat.div_add_mod (n - N₀) m
          calc
            n = N₀ + (n - N₀) := (Nat.add_sub_of_le (by omega)).symm
            _ = N₀ + (m * q + r) := by rw [hdm]
            _ = N₀ + r + q * m := by ring
        have hn_ge_N0 : N₀ ≤ n := by omega
        obtain ⟨hznL, hznU⟩ := hN₀ n hn_ge_N0 i
        have hzn_pos : 0 < (T^[n] z₀) i := lt_of_lt_of_le hL hznL
        have hlip_exp := abs_sub_le_mul_abs_log_sub hzn_pos hznU hxbar hxU.le
        have hlog_le : |u n i - ubar i| ≤ w_max * (κ ^ q * M_box) := by
          calc
            |u n i - ubar i| ≤ w i * wInfNorm w (u n - ubar) :=
              abs_le_mul_wInfNorm hw (u n - ubar) i
            _ ≤ w_max * wInfNorm w (u n - ubar) :=
              mul_le_mul_of_nonneg_right (hw_le_max i) (wInfNorm_nonneg hw _)
            _ ≤ w_max * (κ ^ q * M_box) := by
              apply mul_le_mul_of_nonneg_left _ hw_max_pos.le
              rw [hdecomp]
              exact (hind_log q r).trans
                (mul_le_mul_of_nonneg_left (hu_bound_box _ (by omega)) (pow_nonneg hκ0 q))
        have hpow_cmp : κ ^ q ≤ (ρ ^ (N₀ + m))⁻¹ * ρ ^ n := by
          have h1 : ρ ^ (N₀ + m) ≤ ρ ^ (N₀ + r) :=
            pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
          have h2 : κ ^ q = ρ ^ (q * m) := by rw [← hρm, ← pow_mul, mul_comm]
          have h3 : ρ ^ (N₀ + m) * κ ^ q ≤ ρ ^ n := by
            calc
              ρ ^ (N₀ + m) * κ ^ q = ρ ^ (N₀ + m) * ρ ^ (q * m) := by rw [h2]
              _ ≤ ρ ^ (N₀ + r) * ρ ^ (q * m) :=
                  mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_pos.le _)
              _ = ρ ^ (N₀ + r + q * m) := (pow_add ρ (N₀ + r) (q * m)).symm
              _ = ρ ^ n := by rw [← hdecomp]
          rwa [le_inv_mul_iff₀ (pow_pos hρ_pos _)]
        calc
          |(T^[n] z₀) i - xbar| ≤ U * |u n i - ubar i| := hlip_exp
          _ ≤ U * (w_max * (κ ^ q * M_box)) := mul_le_mul_of_nonneg_left hlog_le hU.le
          _ = (U * w_max * M_box) * κ ^ q := by ring
          _ ≤ (U * w_max * M_box) * ((ρ ^ (N₀ + m))⁻¹ * ρ ^ n) :=
              mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
          _ = C₀ * ρ ^ n := by dsimp [C₀]; ring
    obtain ⟨C₀, hC₀_nonneg, hC₀_bound⟩ := hrate
    refine ⟨?_, C₀, hC₀_nonneg, N₀ + m, hC₀_bound⟩
    rw [tendsto_pi_nhds]
    intro i
    have hlim0 : Tendsto (fun n : ℕ => C₀ * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1).const_mul C₀
    rw [Metric.tendsto_atTop] at hlim0 ⊢
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := hlim0 ε hε
    refine ⟨max (N₀ + m) N₂, fun n hn => ?_⟩
    have h1 := hC₀_bound n (le_trans (le_max_left _ _) hn) i
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    have h2' : C₀ * ρ ^ n < ε := by
      have hnn : 0 ≤ C₀ * ρ ^ n := mul_nonneg hC₀_nonneg (pow_nonneg hρ_nonneg n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      exact h2
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h1 h2'
  · -- Part 2: Lyapunov stability
    intro ε hε
    obtain ⟨gap_log, hgap_def⟩ :
        ∃ gap_log, gap_log = min (Real.log xbar - Real.log L) (Real.log U - Real.log xbar) :=
      ⟨_, rfl⟩
    have hgap_log_pos : 0 < gap_log := by
      rw [hgap_def]
      exact lt_min (sub_pos.mpr (Real.log_lt_log hL hLx)) (sub_pos.mpr (Real.log_lt_log hxbar hxU))
    have gl1 : gap_log ≤ Real.log xbar - Real.log L := by rw [hgap_def]; exact min_le_left _ _
    have gl2 : gap_log ≤ Real.log U - Real.log xbar := by rw [hgap_def]; exact min_le_right _ _
    obtain ⟨r₀, hr₀_def⟩ : ∃ r₀, r₀ = min (gap_log / w_max) (ε / (2 * U * w_max)) := ⟨_, rfl⟩
    have hr₀_pos : 0 < r₀ := by
      rw [hr₀_def]; exact lt_min (div_pos hgap_log_pos hw_max_pos) (by positivity)
    have hr₀_le1 : r₀ ≤ gap_log / w_max := by rw [hr₀_def]; exact min_le_left _ _
    have hr₀_le2 : r₀ ≤ ε / (2 * U * w_max) := by rw [hr₀_def]; exact min_le_right _ _
    have hr₀_box : ∀ u : Fin 3 → ℝ, wInfNorm w (u - ubar) ≤ r₀ →
        ∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U := by
      intro u hu i
      have h1 : |u i - ubar i| ≤ w_max * r₀ := by
        calc
          |u i - ubar i| ≤ w i * wInfNorm w (u - ubar) := abs_le_mul_wInfNorm hw (u - ubar) i
          _ ≤ w_max * r₀ := mul_le_mul (hw_le_max i) hu (wInfNorm_nonneg hw (u - ubar)) hw_max_pos.le
      have h2 : w_max * r₀ ≤ gap_log := (le_div_iff₀' hw_max_pos).mp hr₀_le1
      have habs := abs_le.mp (h1.trans h2)
      have hubar_eq : ubar i = Real.log xbar := rfl
      rw [hubar_eq] at habs
      exact ⟨by linarith, by linarith⟩
    have hr₀_eps : U * (w_max * r₀) < ε := by
      have h1 : 2 * U * w_max * r₀ ≤ ε :=
        (le_div_iff₀' (by positivity : 0 < 2 * U * w_max)).mp hr₀_le2
      nlinarith [mul_pos hU (mul_pos hw_max_pos hr₀_pos)]
    obtain ⟨η, hη_def⟩ : ∃ η, η = min (min (xbar - L) (U - xbar)) (L * w_min * r₀) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      rw [hη_def]
      exact lt_min (lt_min (sub_pos.mpr hLx) (sub_pos.mpr hxU)) (by positivity)
    have hη1 : η ≤ xbar - L := by rw [hη_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hη3 : η ≤ L * w_min * r₀ := by rw [hη_def]; exact min_le_right _ _
    -- Continuity of `T^[j]` (`0 ≤ j < m`) at `zbar`
    have hcont_j : ∀ j : ℕ, ∃ δ_j > 0, ∀ z₀ : Fin 3 → ℝ,
        (∀ i, |z₀ i - xbar| < δ_j) → ∀ i, |(T^[j] z₀) i - xbar| < η := by
      intro j
      have hc : ContinuousAt (T^[j]) zbar :=
        (continuousOn_iterate_pos_octant hpos hcont j).continuousAt
          (isOpen_pos_octant.mem_nhds fun _ => hxbar)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ_j, hδ_pos, hδ⟩ := hc η hη_pos
      refine ⟨δ_j, hδ_pos, fun z₀ hz₀ i => ?_⟩
      have hdist : dist z₀ zbar < δ_j := by
        rw [dist_pi_lt_iff hδ_pos]
        intro k
        simpa [zbar, Real.dist_eq] using hz₀ k
      have hout := hδ hdist
      have hfix : T^[j] zbar = zbar := iterate_fixed heq j
      rw [hfix, dist_pi_lt_iff hη_pos] at hout
      simpa [zbar, Real.dist_eq] using hout i
    choose δ_fn hδ_pos hδ_spec using hcont_j
    let δ := (Finset.range m).inf' ⟨0, Finset.mem_range.mpr hm⟩ δ_fn
    have hδ_gt : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ => hδ_pos j
    refine ⟨δ, hδ_gt, fun z₀ hz₀_pos hz₀_close => ?_⟩
    let u : ℕ → Fin 3 → ℝ := fun n i => Real.log ((T^[n] z₀) i)
    have hexp_u : ∀ n, (fun j => Real.exp (u n j)) = T^[n] z₀ := by
      intro n; ext j
      exact Real.exp_log (iterate_pos_octant hpos n z₀ hz₀_pos j)
    have hbase : ∀ j < m, wInfNorm w (u j - ubar) ≤ r₀ := by
      intro j hj
      have hj_mem : j ∈ Finset.range m := Finset.mem_range.mpr hj
      have hclose_j : ∀ i, |(T^[j] z₀) i - xbar| < η :=
        hδ_spec j z₀ fun i => lt_of_lt_of_le (hz₀_close i) (Finset.inf'_le δ_fn hj_mem)
      rw [wInfNorm_le_iff]
      intro i
      have habs := abs_lt.mp (hclose_j i)
      have hgeL : L ≤ (T^[j] z₀) i := by linarith
      have hlog_le := abs_log_sub_le_div_abs_sub hL hgeL hLx.le
      calc
        |u j i - ubar i| / w i ≤ (|(T^[j] z₀) i - xbar| / L) / w i :=
          div_le_div_of_nonneg_right hlog_le (hw i).le
        _ ≤ (η / L) / w_min := by
          rw [div_div, div_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _)
            (mul_pos hL hw_min_pos)
            (mul_le_mul_of_nonneg_left (hw_min_le i) hL.le) |>.trans
            (div_le_div_of_nonneg_right (hclose_j i).le (mul_pos hL hw_min_pos).le)
        _ ≤ r₀ := by
          rw [div_div, div_le_iff₀ (mul_pos hL hw_min_pos)]
          linarith
    have hind : ∀ (q : ℕ) (j : ℕ), j < m → wInfNorm w (u (j + q * m) - ubar) ≤ r₀ := by
      intro q
      induction q with
      | zero => intro j hj; simpa using hbase j hj
      | succ q ih =>
        intro j hj
        have hprev := ih j hj
        have hu_prev := hr₀_box (u (j + q * m)) hprev
        have hstep := hstep_log (u (j + q * m)) hu_prev
        have hiter : T^[m] (fun k => Real.exp (u (j + q * m) k)) = T^[j + (q + 1) * m] z₀ := by
          rw [hexp_u (j + q * m), ← Function.iterate_add_apply]
          congr 1; ring
        have h1 : wInfNorm w (u (j + (q + 1) * m) - ubar) ≤ κ * wInfNorm w (u (j + q * m) - ubar) := by
          simpa [u, hiter] using hstep
        calc
          wInfNorm w (u (j + (q + 1) * m) - ubar) ≤ κ * r₀ :=
            h1.trans (mul_le_mul_of_nonneg_left hprev hκ0)
          _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right hκ1.le hr₀_pos.le
          _ = r₀ := one_mul r₀
    intro n i
    let q := n / m
    let j := n % m
    have hj : j < m := Nat.mod_lt n hm
    have hn_eq : n = j + q * m := by
      have hdm : m * q + j = n := Nat.div_add_mod n m
      calc
        n = m * q + j := hdm.symm
        _ = j + q * m := by ring
    have hnorm_n : wInfNorm w (u n - ubar) ≤ r₀ := by
      rw [hn_eq]; exact hind q j hj
    have hbox_n := hr₀_box (u n) hnorm_n i
    have hznU : (T^[n] z₀) i ≤ U := by
      have := Real.exp_le_exp.mpr hbox_n.2
      rwa [Real.exp_log (iterate_pos_octant hpos n z₀ hz₀_pos i), Real.exp_log hU] at this
    have hlip_exp := abs_sub_le_mul_abs_log_sub
      (iterate_pos_octant hpos n z₀ hz₀_pos i) hznU hxbar hxU.le
    have hcoord : |u n i - ubar i| ≤ w_max * r₀ := by
      calc
        |u n i - ubar i| ≤ w i * wInfNorm w (u n - ubar) := abs_le_mul_wInfNorm hw (u n - ubar) i
        _ ≤ w_max * r₀ := mul_le_mul (hw_le_max i) hnorm_n (wInfNorm_nonneg hw (u n - ubar)) hw_max_pos.le
    calc
      |(T^[n] z₀) i - xbar| ≤ U * |u n i - ubar i| := hlip_exp
      _ ≤ U * (w_max * r₀) := mul_le_mul_of_nonneg_left hcoord hU.le
      _ < ε := hr₀_eps

/-- **1D Mean-Value Bridge on Convex Log-Boxes:**
If `G : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is differentiable at every point of `Q = [a, b]³` and its
partial-derivative matrix satisfies `∀ p ∈ Q, ∀ i, (∑ j, |(fderiv ℝ (fun y => G y i) p) (Pi.single j 1)| * w j) / w i ≤ κ`,
then `G` is `κ`-Lipschitz in `wInfNorm w` on `Q`. -/
theorem wInfNorm_lipschitz_of_fderiv_bound
    {G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {a b κ : ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i)
    (hdiff : ∀ p : Fin 3 → ℝ, (∀ i, a ≤ p i ∧ p i ≤ b) → DifferentiableAt ℝ G p)
    (hjac : ∀ p : Fin 3 → ℝ, (∀ i, a ≤ p i ∧ p i ≤ b) → ∀ i : Fin 3,
      (∑ j : Fin 3, |(fderiv ℝ (fun y => G y i) p) (Pi.single j 1)| * w j) / w i ≤ κ) :
    ∀ u v : Fin 3 → ℝ,
      (∀ i, a ≤ u i ∧ u i ≤ b) →
      (∀ i, a ≤ v i ∧ v i ≤ b) →
      ∀ i : Fin 3, |G u i - G v i| / w i ≤ κ * wInfNorm w (u - v) := by
  intro u v hu hv i
  let γ : ℝ → Fin 3 → ℝ := fun t j => v j + t * (u j - v j)
  have hγ_box : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 3, a ≤ γ t j ∧ γ t j ≤ b := by
    intro t ht j
    rcases ht with ⟨ht0, ht1⟩
    obtain ⟨u1, u2⟩ := hu j
    obtain ⟨v1, v2⟩ := hv j
    dsimp [γ]
    constructor <;> nlinarith
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u - v) t := by
    intro t
    rw [hasDerivAt_pi]
    intro j
    dsimp [γ]
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id t).mul_const (u j - v j)
  have hGi_diff : ∀ p : Fin 3 → ℝ, (∀ k, a ≤ p k ∧ p k ≤ b) →
      DifferentiableAt ℝ (fun y => G y i) p := by
    intro p hp
    exact (projCLM i).differentiableAt.comp p (hdiff p hp)
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G (γ s) i) ((fderiv ℝ (fun y => G y i) (γ t)) (u - v)) t := by
    intro t ht
    exact (hGi_diff (γ t) (hγ_box t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hcont : ContinuousOn (fun s => G (γ s) i) (Icc 0 1) :=
    fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => G (γ s) i)
    (fun t => (fderiv ℝ (fun y => G y i) (γ t)) (u - v)) (by norm_num : (0 : ℝ) < 1)
    hcont (fun t ht => hcomp_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hγ1 : γ 1 = u := by ext j; dsimp [γ]; ring
  have hγ0 : γ 0 = v := by ext j; dsimp [γ]; ring
  rw [hγ1, hγ0, sub_zero, div_one] at hc_eq
  let L := fderiv ℝ (fun y => G y i) (γ c)
  have huv_decomp : u - v = ∑ j : Fin 3, (u j - v j) • Pi.single j (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply, Fin.sum_univ_three]
    fin_cases k <;> simp
  have hL_eval : G u i - G v i = ∑ j : Fin 3, (u j - v j) * L (Pi.single j 1) := by
    rw [← hc_eq]
    change L (u - v) = _
    conv_lhs => rw [huv_decomp]
    simp [map_sum, map_smul, smul_eq_mul]
  have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hrow := hjac (γ c) (hγ_box c hc_Icc) i
  calc
    |G u i - G v i| / w i = |∑ j : Fin 3, (u j - v j) * L (Pi.single j 1)| / w i := by
        rw [hL_eval]
    _ ≤ (∑ j : Fin 3, |(u j - v j) * L (Pi.single j 1)|) / w i :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw i).le
    _ ≤ (∑ j : Fin 3, (|L (Pi.single j 1)| * w j) * wInfNorm w (u - v)) / w i := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (hw i).le
        rw [abs_mul]
        have h1 := abs_le_mul_wInfNorm hw (u - v) j
        have : |u j - v j| * |L (Pi.single j 1)| ≤
            (w j * wInfNorm w (u - v)) * |L (Pi.single j 1)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        linarith
    _ = ((∑ j : Fin 3, |L (Pi.single j 1)| * w j) / w i) * wInfNorm w (u - v) := by
        rw [← Finset.sum_mul, mul_div_right_comm]
    _ ≤ κ * wInfNorm w (u - v) :=
        mul_le_mul_of_nonneg_right hrow (wInfNorm_nonneg hw _)

theorem differentiableAt_iterate_pos_octant {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hdiff : ∀ z, (∀ i, 0 < z i) → DifferentiableAt ℝ T z) :
    ∀ (m : ℕ) (z : Fin 3 → ℝ), (∀ i, 0 < z i) → DifferentiableAt ℝ (T^[m]) z := by
  intro m
  induction m with
  | zero => intro z _; exact differentiableAt_id
  | succ m ih =>
    intro z hz
    have hEq : T^[m + 1] = T ∘ T^[m] := Function.iterate_succ' T m
    rw [hEq]
    exact (hdiff _ (iterate_pos_octant hpos m z hz)).comp z (ih z hz)

/-- **Eventual Convex Log-Box Contraction Principle — `C¹` Log-Jacobian Form (`Lemma 2.1`):**
For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` (`ContDiffOn ℝ 1 T {z | ∀ i, 0 < z i}`) with equilibrium
`(x̄, x̄, x̄)`, if every positive orbit eventually enters and stays in `[L, U]³` (`0 < L < x̄ < U`)
and `sup_{u ∈ [ln L, ln U]³} ‖D(T^[m])_log(u)‖_{∞, w} ≤ κ < 1`, then `(x̄, x̄, x̄)` is globally
asymptotically stable (globally attracting at rate `κ^{1/m}` and Lyapunov stable). -/
theorem eventual_log_box_jacobian_gas
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {xbar L U κ : ℝ} {m : ℕ} {w : Fin 3 → ℝ}
    (hL : 0 < L) (hLx : L < xbar) (hxU : xbar < U)
    (hm : 1 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hw : ∀ i, 0 < w i)
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hc1 : ContDiffOn ℝ 1 T {z | ∀ i, 0 < z i})
    (heq : T (fun _ => xbar) = fun _ => xbar)
    (habsorb : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3, L ≤ (T^[n] z₀) i ∧ (T^[n] z₀) i ≤ U)
    (hjac : ∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) → ∀ i : Fin 3,
      (∑ j : Fin 3,
        |(fderiv ℝ (fun y => Real.log ((T^[m] (fun k => Real.exp (y k))) i)) u)
          (Pi.single j 1)| * w j) / w i ≤ κ) :
    (∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      Tendsto (fun n => T^[n] z₀) atTop (𝓝 (fun _ => xbar)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ i : Fin 3,
        |(T^[n] z₀) i - xbar| ≤ C₀ * (κ ^ ((1 : ℝ) / (m : ℝ))) ^ n) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      (∀ i, |z₀ i - xbar| < δ) → ∀ n : ℕ, ∀ i : Fin 3, |(T^[n] z₀) i - xbar| < ε) := by
  have hdiffT : ∀ z, (∀ i, 0 < z i) → DifferentiableAt ℝ T z := fun z hz =>
    (hc1.contDiffAt (isOpen_pos_octant.mem_nhds hz)).differentiableAt one_ne_zero
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u i =>
    Real.log ((T^[m] (fun k => Real.exp (u k))) i)
  have hdiffG : ∀ p : Fin 3 → ℝ, DifferentiableAt ℝ G p := by
    intro p
    rw [differentiableAt_pi]
    intro i
    have hexp_diff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => fun k => Real.exp (y k)) p := by
      rw [differentiableAt_pi]
      intro k
      exact (hasFDerivAt_exp_coord k p).differentiableAt
    have hTm_diff : DifferentiableAt ℝ (T^[m]) (fun k => Real.exp (p k)) :=
      differentiableAt_iterate_pos_octant hpos hdiffT m _ fun k => Real.exp_pos (p k)
    have hproj_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z i)
        (T^[m] (fun k => Real.exp (p k))) :=
      (projCLM i).differentiableAt
    have hstep_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => (T^[m] z) i)
        (fun k => Real.exp (p k)) :=
      hproj_diff.comp (fun k => Real.exp (p k)) hTm_diff
    have hcoord_diff : DifferentiableAt ℝ (fun y => (T^[m] (fun k => Real.exp (y k))) i) p := by
      exact hstep_diff.comp p hexp_diff
    have hpos_i : (T^[m] (fun k => Real.exp (p k))) i ≠ 0 :=
      (iterate_pos_octant hpos m _ (fun k => Real.exp_pos (p k)) i).ne'
    exact hcoord_diff.log hpos_i
  have hlip := wInfNorm_lipschitz_of_fderiv_bound (G := G)
    (a := Real.log L) (b := Real.log U) hw (fun p _ => hdiffG p) hjac
  exact eventual_log_box_lipschitz_gas hL hLx hxU hm hκ0 hκ1 hw hpos hc1.continuousOn heq
    habsorb hlip

/-! ## 4. State Map & Exact Log-Jacobian Chain Rule for Equation #176 -/

/-- State-space companion map `T(z_0, z_1, z_2) = (z_1, z_2, (α + β z_2 + z_0) / (C z_1 + z_0))`. -/
def case176StateMap (α β C : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1, z 2, case176Step α β C (z 0) (z 1) (z 2)]

theorem case176StateMap_pos {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    (z : Fin 3 → ℝ) (hz : ∀ i, 0 < z i) : ∀ i, 0 < case176StateMap α β C z i := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 2
  · dsimp [case176StateMap, case176Step]
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
    positivity

theorem case176StateMap_contDiffOn {α β C : ℝ} (hC : 0 < C) :
    ContDiffOn ℝ 1 (case176StateMap α β C) {z | ∀ i, 0 < z i} := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact (projCLM 1).contDiff.contDiffOn
  · exact (projCLM 2).contDiff.contDiffOn
  · dsimp [case176StateMap, case176Step]
    have hc0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 0) {z | ∀ i, 0 < z i} :=
      (projCLM 0).contDiff.contDiffOn
    have hc1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 1) {z | ∀ i, 0 < z i} :=
      (projCLM 1).contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 2) {z | ∀ i, 0 < z i} :=
      (projCLM 2).contDiff.contDiffOn
    have hnum : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => α + β * z 2 + z 0) {z | ∀ i, 0 < z i} :=
      (contDiffOn_const.add (contDiffOn_const.mul hc2)).add hc0
    have hden : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => C * z 1 + z 0) {z | ∀ i, 0 < z i} :=
      (contDiffOn_const.mul hc1).add hc0
    exact hnum.div hden fun z hz => by
      have h0 := hz 0; have h1 := hz 1
      exact (by positivity : 0 < C * z 1 + z 0).ne'

theorem case176StateMap_fixed {α β C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) :
    case176StateMap α β C (fun _ => case176Equilibrium α β C) =
      fun _ => case176Equilibrium α β C := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp [case176StateMap, case176Step]
    exact ((case176Equilibrium_iff hα hβ hC _ (case176Equilibrium_pos hα hβ hC)).mpr rfl).symm

theorem case176StateMap_orbit_iterate {α β C : ℝ} {x : ℕ → ℝ}
    (hx : IsPositiveCase176Orbit α β C x) (n : ℕ) :
    (case176StateMap α β C)^[n] ![x 0, x 1, x 2] = ![x n, x (n + 1), x (n + 2)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [case176StateMap, hx.2 n, Nat.add_assoc]

/-- Exact bottom row `[p_1 - q_1, -q_2, p_3]` of `D T_log` evaluated at `z = (z_0, z_1, z_2)`. -/
def case176LogJacRow (α β C : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let num := α + β * z 2 + z 0
  let den := C * z 1 + z 0
  ![z 0 / num - z 0 / den, -(C * z 1 / den), β * z 2 / num]

/-- Exact `m`-step log-Jacobian matrix `D(T^[m])_log(u)` computed along the positive orbit
starting at `z = exp u`. -/
def case176LogJacMat (α β C : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ
  | 0, _ => fun i j => if i = j then 1 else 0
  | m + 1, z =>
      let zm := (case176StateMap α β C)^[m] z
      let r := case176LogJacRow α β C zm
      let J := case176LogJacMat α β C m z
      ![J 1, J 2, fun c => r 0 * J 0 c + r 1 * J 1 c + r 2 * J 2 c]

theorem hasFDerivAt_case176_log_iterate {α β C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) (m : ℕ) (u : Fin 3 → ℝ) :
    let z0 : Fin 3 → ℝ := fun k => Real.exp (u k)
    let J := case176LogJacMat α β C m z0
    ∀ i : Fin 3, HasFDerivAt
      (fun y : Fin 3 → ℝ => Real.log (((case176StateMap α β C)^[m] (fun k => Real.exp (y k))) i))
      (rowCLM (J i)) u := by
  intro z0
  induction m with
  | zero =>
    intro J i
    have hEq : (fun y : Fin 3 → ℝ =>
        Real.log (((case176StateMap α β C)^[0] (fun k => Real.exp (y k))) i)) =
        fun y : Fin 3 → ℝ => y i := by
      ext y; simp [Real.log_exp]
    rw [hEq]
    have hp := (projCLM i).hasFDerivAt (x := u)
    refine hp.congr_fderiv ?_
    ext h
    simp [J, case176LogJacMat, rowCLM_apply]
  | succ m ih =>
    intro J i
    let Gm : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y k =>
      Real.log (((case176StateMap α β C)^[m] (fun r => Real.exp (y r))) k)
    let Jm := case176LogJacMat α β C m z0
    have hGm_pi : HasFDerivAt Gm (ContinuousLinearMap.pi fun k => rowCLM (Jm k)) u :=
      hasFDerivAt_pi.mpr (ih)
    have hGm_eq_exp : ∀ y : Fin 3 → ℝ,
        (fun k => Real.exp (Gm y k)) = (case176StateMap α β C)^[m] (fun r => Real.exp (y r)) := by
      intro y; ext k
      exact Real.exp_log (iterate_pos_octant (case176StateMap_pos hα hβ hC) m _
        (fun r => Real.exp_pos (y r)) k)
    fin_cases i
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 0))
        (rowCLM (J 0)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 0)) =
          fun y => Gm y 1 := by
        ext y
        rw [Function.iterate_succ_apply']
        dsimp [case176StateMap, Gm]
      rw [hEq]
      simpa [J, case176LogJacMat, Jm] using ih 1
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 1))
        (rowCLM (J 1)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 1)) =
          fun y => Gm y 2 := by
        ext y
        rw [Function.iterate_succ_apply']
        dsimp [case176StateMap, Gm]
      rw [hEq]
      simpa [J, case176LogJacMat, Jm] using ih 2
    · -- Coordinate 2: compose `T_log`'s row 2 with `Gm`!
      change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 2))
        (rowCLM (J 2)) u
      let T2_log : (Fin 3 → ℝ) → ℝ := fun w =>
        Real.log ((α + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + β * Real.exp (w 2)) /
          (0 + 1 * Real.exp (w 0) + C * Real.exp (w 1) + 0 * Real.exp (w 2)))
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case176StateMap α β C)^[m + 1] (fun k => Real.exp (y k))) 2)) =
          T2_log ∘ Gm := by
        ext y
        rw [Function.comp_apply, Function.iterate_succ_apply', ← hGm_eq_exp y]
        dsimp [case176StateMap, case176Step, T2_log]
        congr 2 <;> ring
      rw [hEq]
      let wm := Gm u
      have hwm_exp : (fun k => Real.exp (wm k)) = (case176StateMap α β C)^[m] z0 := hGm_eq_exp u
      have hN_pos : 0 < α + 1 * Real.exp (wm 0) + 0 * Real.exp (wm 1) + β * Real.exp (wm 2) := by
        positivity
      have hD_pos : 0 < 0 + 1 * Real.exp (wm 0) + C * Real.exp (wm 1) + 0 * Real.exp (wm 2) := by
        positivity
      have hdN := (hasFDerivAt_affine_exp α ![1, 0, β] wm).log hN_pos.ne'
      have hdD := (hasFDerivAt_affine_exp 0 ![1, C, 0] wm).log hD_pos.ne'
      have hT2_eq : T2_log = fun w =>
          Real.log (α + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + β * Real.exp (w 2)) -
          Real.log (0 + 1 * Real.exp (w 0) + C * Real.exp (w 1) + 0 * Real.exp (w 2)) := by
        ext w
        exact Real.log_div (by positivity) (by positivity)
      have hdT2 : HasFDerivAt T2_log
          (rowCLM (case176LogJacRow α β C ((case176StateMap α β C)^[m] z0))) wm := by
        rw [hT2_eq]
        refine (hdN.sub hdD).congr_fderiv ?_
        ext h
        have hw0 : Real.exp (wm 0) = ((case176StateMap α β C)^[m] z0) 0 := congrFun hwm_exp 0
        have hw1 : Real.exp (wm 1) = ((case176StateMap α β C)^[m] z0) 1 := congrFun hwm_exp 1
        have hw2 : Real.exp (wm 2) = ((case176StateMap α β C)^[m] z0) 2 := congrFun hwm_exp 2
        simp [rowCLM_apply, Fin.sum_univ_three, case176LogJacRow, hw0, hw1, hw2, div_eq_inv_mul]
        ring
      have hcomp := hdT2.comp u hGm_pi
      refine hcomp.congr_fderiv ?_
      ext h
      simp [J, case176LogJacMat, Jm, rowCLM_apply, Fin.sum_univ_three]
      ring

theorem fderiv_case176_log_iterate_single {α β C : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) (m : ℕ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    (fderiv ℝ
      (fun y : Fin 3 → ℝ => Real.log (((case176StateMap α β C)^[m] (fun k => Real.exp (y k))) i)) u)
      (Pi.single j 1) =
    case176LogJacMat α β C m (fun k => Real.exp (u k)) i j := by
  rw [(hasFDerivAt_case176_log_iterate hα hβ hC m u i).fderiv, rowCLM_single]

/-! ## 5. Three-Step Bernstein `(2, 2)` Tail-Box Tightening Over `ℚ` -/

/-- Exact cleared-denominator three-step identity along any positive orbit of Equation #176. -/
theorem three_step_eq_general {α β C : ℝ} {x : ℕ → ℝ} (hC : 0 < C)
    (hx : IsPositiveCase176Orbit α β C x) (n : ℕ) :
    let t := x n
    let u := x (n + 1)
    let v := x (n + 2)
    x (n + 5) * ((C * v + u) * (C * (α + β * v + t) + v * (C * u + t))) =
      ((α + v) * (C * v + u) + β * (α + u)) * (C * u + t) + β ^ 2 * (α + β * v + t) := by
  dsimp only
  have e0 := general_step_eq hC hx n
  have e1 := general_step_eq hC hx (n + 1)
  have e2 := general_step_eq hC hx (n + 2)
  rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega,
    show n + 1 + 2 = n + 3 by omega] at e1
  rw [show n + 2 + 3 = n + 5 by omega, show n + 2 + 1 = n + 3 by omega,
    show n + 2 + 2 = n + 4 by omega] at e2
  linear_combination
    (C * x (n + 2) + x (n + 1)) * (C * x (n + 1) + x n) * e2 +
    β * (C * x (n + 1) + x n) * e1 +
    (β ^ 2 - x (n + 5) * C * (C * x (n + 2) + x (n + 1))) * e0

def bernsteinBasis (l s : ℝ) : Fin 3 → ℝ → ℝ
  | 0, x => (s - x) ^ 2
  | 1, x => (s - x) * (x - l)
  | 2, x => (x - l) ^ 2

def bernsteinMatRow (l s : ℚ) : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 1 | 0, 1 => l     | 0, 2 => l ^ 2
  | 1, 0 => 2 | 1, 1 => l + s | 1, 2 => 2 * l * s
  | 2, 0 => 1 | 2, 1 => s     | 2, 2 => s ^ 2

def bernsteinCoeffQ (c : Fin 3 → Fin 3 → ℚ) (l s : ℚ) (a b : Fin 3) : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3, bernsteinMatRow l s a i * c i j * bernsteinMatRow l s b j

theorem bivariate_quad_bernstein_identity (c : Fin 3 → Fin 3 → ℚ) (l s : ℚ) (u v : ℝ) :
    ((s : ℝ) - (l : ℝ)) ^ 4 *
      (∑ i : Fin 3, ∑ j : Fin 3, (c i j : ℝ) * u ^ (i : ℕ) * v ^ (j : ℕ)) =
    ∑ a : Fin 3, ∑ b : Fin 3,
      (bernsteinCoeffQ c l s a b : ℝ) *
        bernsteinBasis (l : ℝ) (s : ℝ) a u * bernsteinBasis (l : ℝ) (s : ℝ) b v := by
  simp only [bernsteinCoeffQ, bernsteinMatRow, bernsteinBasis, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Rat.cast_mul,
    Rat.cast_add, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
  ring

def checkBernsteinNonneg (c : Fin 3 → Fin 3 → ℚ) (l s : ℚ) : Bool :=
  decide (∀ a : Fin 3, ∀ b : Fin 3, 0 ≤ bernsteinCoeffQ c l s a b)

theorem bivariate_quad_nonneg_of_check {c : Fin 3 → Fin 3 → ℚ} {l s : ℚ}
    (hls : l < s) (hchk : checkBernsteinNonneg c l s = true)
    {u v : ℝ} (hu1 : (l : ℝ) ≤ u) (hu2 : u ≤ (s : ℝ))
    (hv1 : (l : ℝ) ≤ v) (hv2 : v ≤ (s : ℝ)) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (c i j : ℝ) * u ^ (i : ℕ) * v ^ (j : ℕ) := by
  have hcoef : ∀ a b : Fin 3, (0 : ℝ) ≤ (bernsteinCoeffQ c l s a b : ℝ) := by
    have hd : ∀ a : Fin 3, ∀ b : Fin 3, 0 ≤ bernsteinCoeffQ c l s a b := of_decide_eq_true hchk
    intro a b; exact_mod_cast hd a b
  have hphi : ∀ (w : ℝ), (l : ℝ) ≤ w → w ≤ (s : ℝ) → ∀ a : Fin 3,
      0 ≤ bernsteinBasis (l : ℝ) (s : ℝ) a w := by
    intro w hw1 hw2 a
    fin_cases a <;> dsimp [bernsteinBasis]
    · positivity
    · exact mul_nonneg (by linarith) (by linarith)
    · positivity
  have hrhs : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
      (bernsteinCoeffQ c l s a b : ℝ) *
        bernsteinBasis (l : ℝ) (s : ℝ) a u * bernsteinBasis (l : ℝ) (s : ℝ) b v :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hcoef a b) (hphi u hu1 hu2 a)) (hphi v hv1 hv2 b)
  rw [← bivariate_quad_bernstein_identity] at hrhs
  have hsl_pos : (0 : ℝ) < ((s : ℝ) - (l : ℝ)) ^ 4 := by
    have : (l : ℝ) < (s : ℝ) := by exact_mod_cast hls
    positivity
  exact nonneg_of_mul_nonneg_right hrhs hsl_pos

/-- Exact degree-`(2, 2)` polynomial coefficients in `(u, v)` of
`Num_3(t0, u, v) - m * Den_3(t0, u, v)` (`upper = false`) or
`m * Den_3(t0, u, v) - Num_3(t0, u, v)` (`upper = true`). -/
def g3PolyCoeffs (α β C t0 m : ℚ) (upper : Bool) : Fin 3 → Fin 3 → ℚ :=
  let n00 := α * β * t0 + β ^ 2 * (α + t0)
  let n01 := α * C * t0 + β ^ 3
  let n02 := C * t0
  let n10 := (α + β) * t0 + α * β * C
  let n11 := t0 + α * C ^ 2
  let n12 := C ^ 2
  let n20 := (α + β) * C
  let n21 := C
  let n22 : ℚ := 0
  let r00 := C * (α + t0)
  let r01 := C * β + t0
  let d00 : ℚ := 0
  let d01 := C * r00
  let d02 := C * r01
  let d10 := r00
  let d11 := r01
  let d12 := C ^ 2
  let d20 : ℚ := 0
  let d21 := C
  let d22 : ℚ := 0
  let N : Fin 3 → Fin 3 → ℚ := ![![n00, n01, n02], ![n10, n11, n12], ![n20, n21, n22]]
  let D : Fin 3 → Fin 3 → ℚ := ![![d00, d01, d02], ![d10, d11, d12], ![d20, d21, d22]]
  if upper then fun i j => m * D i j - N i j else fun i j => N i j - m * D i j

theorem g3PolyCoeffs_eval_lower (α β C t0 m : ℚ) (u v : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (g3PolyCoeffs α β C t0 m false i j : ℝ) * u ^ (i : ℕ) * v ^ (j : ℕ)) =
      (((α : ℝ) + v) * ((C : ℝ) * v + u) + (β : ℝ) * ((α : ℝ) + u)) * ((C : ℝ) * u + (t0 : ℝ)) +
        (β : ℝ) ^ 2 * ((α : ℝ) + (β : ℝ) * v + (t0 : ℝ)) -
      (m : ℝ) * (((C : ℝ) * v + u) *
        ((C : ℝ) * ((α : ℝ) + (β : ℝ) * v + (t0 : ℝ)) + v * ((C : ℝ) * u + (t0 : ℝ)))) := by
  simp only [g3PolyCoeffs, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero]
  ring

theorem g3PolyCoeffs_eval_upper (α β C t0 m : ℚ) (u v : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (g3PolyCoeffs α β C t0 m true i j : ℝ) * u ^ (i : ℕ) * v ^ (j : ℕ)) =
      (m : ℝ) * (((C : ℝ) * v + u) *
        ((C : ℝ) * ((α : ℝ) + (β : ℝ) * v + (t0 : ℝ)) + v * ((C : ℝ) * u + (t0 : ℝ)))) -
      ((((α : ℝ) + v) * ((C : ℝ) * v + u) + (β : ℝ) * ((α : ℝ) + u)) * ((C : ℝ) * u + (t0 : ℝ)) +
        (β : ℝ) ^ 2 * ((α : ℝ) + (β : ℝ) * v + (t0 : ℝ))) := by
  simp only [g3PolyCoeffs, ↓reduceIte, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero]
  ring

def checkStageStep (α β C l s l' s' : ℚ) : Bool :=
  decide (0 < l ∧ l ≤ l' ∧ l' < s' ∧ s' ≤ s) &&
  (decide (l = l') ||
    (checkBernsteinNonneg (g3PolyCoeffs α β C l l' false) l s &&
      checkBernsteinNonneg (g3PolyCoeffs α β C s l' false) l s)) &&
  (decide (s' = s) ||
    (checkBernsteinNonneg (g3PolyCoeffs α β C l' s' true) l' s &&
      checkBernsteinNonneg (g3PolyCoeffs α β C s s' true) l' s))

theorem stage_step_sound {α β C l s l' s' : ℚ}
    (hC : 0 < C) (hchk : checkStageStep α β C l s l' s' = true)
    {x : ℕ → ℝ} (hx : IsPositiveCase176Orbit (α : ℝ) (β : ℝ) (C : ℝ) x)
    {N : ℕ} (hbox : ∀ n ≥ N, (l : ℝ) ≤ x n ∧ x n ≤ (s : ℝ)) :
    ∀ n ≥ N + 10, (l' : ℝ) ≤ x n ∧ x n ≤ (s' : ℝ) := by
  unfold checkStageStep at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hord_dec, hlo_disj⟩, hhi_disj⟩
  obtain ⟨_hl_pos, hll', hl's', hs's⟩ := of_decide_eq_true hord_dec
  have hls : l < s := lt_of_le_of_lt hll' (lt_of_lt_of_le hl's' hs's)
  have hl's : l' < s := lt_of_lt_of_le hl's' hs's
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  -- Step 1: `x m ∈ [l', s]` for all `m ≥ N + 5`
  have hmid : ∀ m ≥ N + 5, (l' : ℝ) ≤ x m ∧ x m ≤ (s : ℝ) := by
    intro m hm
    refine ⟨?_, (hbox m (by omega)).2⟩
    rcases Bool.or_eq_true_iff.mp hlo_disj with hleq | hl_both
    · have heq : l = l' := of_decide_eq_true hleq
      rw [← heq]
      exact (hbox m (by omega)).1
    · obtain ⟨hlo_l, hlo_s⟩ := Bool.and_eq_true_iff.mp hl_both
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      obtain ⟨ht1, ht2⟩ := hbox k (by omega)
      obtain ⟨hu1, hu2⟩ := hbox (k + 1) (by omega)
      obtain ⟨hv1, hv2⟩ := hbox (k + 2) (by omega)
      have hPl := bivariate_quad_nonneg_of_check hls hlo_l hu1 hu2 hv1 hv2
      have hPs := bivariate_quad_nonneg_of_check hls hlo_s hu1 hu2 hv1 hv2
      rw [g3PolyCoeffs_eval_lower] at hPl hPs
      let P_t := fun τ : ℝ =>
        (((α : ℝ) + x (k + 2)) * ((C : ℝ) * x (k + 2) + x (k + 1)) +
          (β : ℝ) * ((α : ℝ) + x (k + 1))) * ((C : ℝ) * x (k + 1) + τ) +
        (β : ℝ) ^ 2 * ((α : ℝ) + (β : ℝ) * x (k + 2) + τ) -
        (l' : ℝ) * (((C : ℝ) * x (k + 2) + x (k + 1)) *
          ((C : ℝ) * ((α : ℝ) + (β : ℝ) * x (k + 2) + τ) + x (k + 2) * ((C : ℝ) * x (k + 1) + τ)))
      have haff : ((s : ℝ) - (l : ℝ)) * P_t (x k) =
          ((s : ℝ) - x k) * P_t (l : ℝ) + (x k - (l : ℝ)) * P_t (s : ℝ) := by
        dsimp [P_t]; ring
      have hPt_nonneg : 0 ≤ P_t (x k) := by
        have hprod : 0 ≤ ((s : ℝ) - (l : ℝ)) * P_t (x k) := by
          rw [haff]
          exact add_nonneg (mul_nonneg (by linarith) hPl) (mul_nonneg (by linarith) hPs)
        have hslR : (0 : ℝ) < (s : ℝ) - (l : ℝ) := sub_pos.mpr (by exact_mod_cast hls)
        exact nonneg_of_mul_nonneg_right hprod hslR
      have heq3 := three_step_eq_general hCR hx k
      have hden_pos : 0 < ((C : ℝ) * x (k + 2) + x (k + 1)) *
          ((C : ℝ) * ((α : ℝ) + (β : ℝ) * x (k + 2) + x k) +
            x (k + 2) * ((C : ℝ) * x (k + 1) + x k)) := by
        have hk0 := hx.1 k; have hk1 := hx.1 (k + 1); have hk2 := hx.1 (k + 2)
        have he0 := general_step_eq hCR hx k
        have hk3 := hx.1 (k + 3)
        have hnum_pos : 0 < (α : ℝ) + (β : ℝ) * x (k + 2) + x k := by
          rw [← he0]; positivity
        positivity
      dsimp [P_t] at hPt_nonneg
      rw [← heq3] at hPt_nonneg
      exact le_of_mul_le_mul_right (by linarith) hden_pos
  -- Step 2: `x n ∈ [l', s']` for all `n ≥ N + 10`
  intro n hn
  refine ⟨(hmid n (by omega)).1, ?_⟩
  rcases Bool.or_eq_true_iff.mp hhi_disj with hseq | hhi_both
  · have heq : s' = s := of_decide_eq_true hseq
    rw [heq]
    exact (hmid n (by omega)).2
  · obtain ⟨hhi_l, hhi_s⟩ := Bool.and_eq_true_iff.mp hhi_both
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    obtain ⟨ht1, ht2⟩ := hmid k (by omega)
    obtain ⟨hu1, hu2⟩ := hmid (k + 1) (by omega)
    obtain ⟨hv1, hv2⟩ := hmid (k + 2) (by omega)
    have hQl := bivariate_quad_nonneg_of_check hl's hhi_l hu1 hu2 hv1 hv2
    have hQs := bivariate_quad_nonneg_of_check hl's hhi_s hu1 hu2 hv1 hv2
    rw [g3PolyCoeffs_eval_upper] at hQl hQs
    let Q_t := fun τ : ℝ =>
      (s' : ℝ) * (((C : ℝ) * x (k + 2) + x (k + 1)) *
        ((C : ℝ) * ((α : ℝ) + (β : ℝ) * x (k + 2) + τ) + x (k + 2) * ((C : ℝ) * x (k + 1) + τ))) -
      ((((α : ℝ) + x (k + 2)) * ((C : ℝ) * x (k + 2) + x (k + 1)) +
          (β : ℝ) * ((α : ℝ) + x (k + 1))) * ((C : ℝ) * x (k + 1) + τ) +
        (β : ℝ) ^ 2 * ((α : ℝ) + (β : ℝ) * x (k + 2) + τ))
    have haff : ((s : ℝ) - (l' : ℝ)) * Q_t (x k) =
        ((s : ℝ) - x k) * Q_t (l' : ℝ) + (x k - (l' : ℝ)) * Q_t (s : ℝ) := by
      dsimp [Q_t]; ring
    have hQt_nonneg : 0 ≤ Q_t (x k) := by
      have hprod : 0 ≤ ((s : ℝ) - (l' : ℝ)) * Q_t (x k) := by
        rw [haff]
        exact add_nonneg (mul_nonneg (by linarith) hQl) (mul_nonneg (by linarith) hQs)
      have hslR : (0 : ℝ) < (s : ℝ) - (l' : ℝ) := sub_pos.mpr (by exact_mod_cast hl's)
      exact nonneg_of_mul_nonneg_right hprod hslR
    have heq3 := three_step_eq_general hCR hx k
    have hden_pos : 0 < ((C : ℝ) * x (k + 2) + x (k + 1)) *
        ((C : ℝ) * ((α : ℝ) + (β : ℝ) * x (k + 2) + x k) +
          x (k + 2) * ((C : ℝ) * x (k + 1) + x k)) := by
      have hk0 := hx.1 k; have hk1 := hx.1 (k + 1); have hk2 := hx.1 (k + 2)
      have he0 := general_step_eq hCR hx k
      have hk3 := hx.1 (k + 3)
      have hnum_pos : 0 < (α : ℝ) + (β : ℝ) * x (k + 2) + x k := by
        rw [← he0]; positivity
      positivity
    dsimp [Q_t] at hQt_nonneg
    rw [← heq3] at hQt_nonneg
    exact le_of_mul_le_mul_right (by linarith) hden_pos

def checkStageChain (α β C : ℚ) : List (ℚ × ℚ) → Bool
  | [] => false
  | [_] => true
  | (l, s) :: (l', s') :: rest =>
      checkStageStep α β C l s l' s' && checkStageChain α β C ((l', s') :: rest)

theorem stage_chain_sound {α β C : ℚ} (hC : 0 < C) :
    ∀ (stages : List (ℚ × ℚ)) (l₀ s₀ l_f s_f : ℚ),
      stages.head? = some (l₀, s₀) →
      stages.getLast? = some (l_f, s_f) →
      checkStageChain α β C stages = true →
      ∀ {x : ℕ → ℝ}, IsPositiveCase176Orbit (α : ℝ) (β : ℝ) (C : ℝ) x →
      (∃ N, ∀ n ≥ N, (l₀ : ℝ) ≤ x n ∧ x n ≤ (s₀ : ℝ)) →
      ∃ N', ∀ n ≥ N', (l_f : ℝ) ≤ x n ∧ x n ≤ (s_f : ℝ)
  | [], _, _, _, _, hhead, _, _, _, _, _ => by simp at hhead
  | [(l, s)], l₀, s₀, l_f, s_f, hhead, hlast, _, _, _, hbox => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      rcases hhead with ⟨rfl, rfl⟩
      rcases hlast with ⟨rfl, rfl⟩
      exact hbox
  | (l, s) :: (l', s') :: rest, l₀, s₀, l_f, s_f, hhead, hlast, hchk, x, hx, ⟨N, hN⟩ => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      simp only [checkStageChain, Bool.and_eq_true] at hchk
      have hnext := stage_step_sound hC hchk.1 hx hN
      have hlast' : ((l', s') :: rest).getLast? = some (l_f, s_f) := by
        simpa using hlast
      exact stage_chain_sound hC ((l', s') :: rest) l' s' l_f s_f rfl hlast' hchk.2 hx ⟨N + 10, hnext⟩

/-! ## 6. Integer-Scaled (`S = 10^6`) Outward Interval Certifier for `D(T^6)_log` -/

abbrev Iv := ℤ × ℤ

def ivScale : ℤ := 1000000

/-- `inIv I x` means `I.1 ≤ 10^6 * x ≤ I.2`. -/
def inIv (I : Iv) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ (ivScale : ℝ) * x ∧ (ivScale : ℝ) * x ≤ (I.2 : ℝ)

def cdivZ (a b : ℤ) : ℤ := -((-a) / b)

theorem mul_ediv_le_int (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (b : ℝ) * ((a / b : ℤ) : ℝ) ≤ (a : ℝ) := by
  have h1 := Int.emod_add_mul_ediv a b
  have h2 := Int.emod_nonneg a hb.ne'
  have h3 : b * (a / b) ≤ a := by omega
  exact_mod_cast h3

theorem le_mul_cdivZ (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ (b : ℝ) * (cdivZ a b : ℝ) := by
  unfold cdivZ
  have h1 := Int.emod_add_mul_ediv (-a) b
  have h2 := Int.emod_nonneg (-a) hb.ne'
  have h3 : a ≤ -(b * ((-a) / b)) := by omega
  rw [← Int.mul_neg] at h3
  exact_mod_cast h3

def ivAdd (I J : Iv) : Iv := (I.1 + J.1, I.2 + J.2)
def ivNeg (I : Iv) : Iv := (-I.2, -I.1)
def ivSub (I J : Iv) : Iv := (I.1 - J.2, I.2 - J.1)
def ivAbsHi (I : Iv) : ℤ := max (-I.1) I.2

def ivMul (I J : Iv) : Iv :=
  let p1 := I.1 * J.1
  let p2 := I.1 * J.2
  let p3 := I.2 * J.1
  let p4 := I.2 * J.2
  (min (min p1 p2) (min p3 p4) / ivScale,
    cdivZ (max (max p1 p2) (max p3 p4)) ivScale)

/-- Monotonic enclosure for `x / (A + x)` when `x ≥ 0`, `A ≥ 0`, `A + x > 0`. -/
def ivRatioSelf (xI AI : Iv) : Iv :=
  ((ivScale * xI.1) / (AI.2 + xI.1), cdivZ (ivScale * xI.2) (AI.1 + xI.2))

/-- Monotonic fractional-linear enclosure for `(A + u) / (B + u)` when `B + u > 0`. -/
def ivFracLin (AI BI uI : Iv) : Iv :=
  let lo1 := (ivScale * (AI.1 + uI.1)) / (BI.2 + uI.1)
  let lo2 := (ivScale * (AI.1 + uI.2)) / (BI.2 + uI.2)
  let hi1 := cdivZ (ivScale * (AI.2 + uI.1)) (BI.1 + uI.1)
  let hi2 := cdivZ (ivScale * (AI.2 + uI.2)) (BI.1 + uI.2)
  (min lo1 lo2, max hi1 hi2)

theorem inIv_add {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivAdd I J) (x + y) := by
  unfold inIv ivAdd at *
  push_cast
  constructor <;> linarith

theorem inIv_neg {I : Iv} {x : ℝ} (hx : inIv I x) :
    inIv (ivNeg I) (-x) := by
  unfold inIv ivNeg at *
  push_cast
  constructor <;> linarith

theorem inIv_sub {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivSub I J) (x - y) := by
  unfold inIv ivSub at *
  push_cast
  constructor <;> linarith

theorem inIv_abs_le {I : Iv} {x : ℝ} (hx : inIv I x) :
    (ivScale : ℝ) * |x| ≤ (ivAbsHi I : ℝ) := by
  have hS : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  rw [← abs_of_pos hS, ← abs_mul]
  unfold ivAbsHi
  push_cast
  exact abs_le.mpr ⟨by linarith [hx.1, le_max_left (-I.1 : ℝ) (I.2 : ℝ)],
    hx.2.trans (le_max_right (-I.1 : ℝ) (I.2 : ℝ))⟩

theorem rect_product_bounds {a₁ a₂ b₁ b₂ X Y : ℝ}
    (hX1 : a₁ ≤ X) (hX2 : X ≤ a₂) (hY1 : b₁ ≤ Y) (hY2 : Y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ X * Y ∧
    X * Y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  have hlinY : ∀ c : ℝ, min (c * b₁) (c * b₂) ≤ c * Y ∧ c * Y ≤ max (c * b₁) (c * b₂) := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hY1 hc),
        (mul_le_mul_of_nonneg_left hY2 hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hY2 hc),
        (mul_le_mul_of_nonpos_left hY1 hc).trans (le_max_left _ _)⟩
  have hlinX : min (a₁ * Y) (a₂ * Y) ≤ X * Y ∧ X * Y ≤ max (a₁ * Y) (a₂ * Y) := by
    rcases le_total 0 Y with hY | hY
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hX1 hY),
        (mul_le_mul_of_nonneg_right hX2 hY).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hX2 hY),
        (mul_le_mul_of_nonpos_right hX1 hY).trans (le_max_left _ _)⟩
  constructor
  · exact le_trans (min_le_min (hlinY a₁).1 (hlinY a₂).1) hlinX.1
  · exact le_trans hlinX.2 (max_le_max (hlinY a₁).2 (hlinY a₂).2)

theorem inIv_mul {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivMul I J) (x * y) := by
  unfold inIv ivMul at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  obtain ⟨hlo, hhi⟩ := rect_product_bounds hx.1 hx.2 hy.1 hy.2
  have hprod_eq : ((ivScale : ℝ) * x) * ((ivScale : ℝ) * y) =
      (ivScale : ℝ) * ((ivScale : ℝ) * (x * y)) := by ring
  rw [hprod_eq] at hlo hhi
  have h1 := mul_ediv_le_int
    (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2))) hS_int
  have h2 := le_mul_cdivZ
    (max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2))) hS_int
  push_cast at h1 h2
  exact ⟨le_of_mul_le_mul_left (h1.trans hlo) hS, le_of_mul_le_mul_left (hhi.trans h2) hS⟩

theorem inIv_ratioSelf {xI AI : Iv} {x A : ℝ}
    (hx0 : 0 ≤ xI.1) (hA0 : 0 ≤ AI.1) (hsum : 0 < AI.1 + xI.1)
    (hx : inIv xI x) (hA : inIv AI A) :
    inIv (ivRatioSelf xI AI) (x / (A + x)) := by
  unfold inIv ivRatioSelf at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  have hxI_le : xI.1 ≤ xI.2 := by
    have : (xI.1 : ℝ) ≤ (xI.2 : ℝ) := hx.1.trans hx.2
    exact_mod_cast this
  have hAI_le : AI.1 ≤ AI.2 := by
    have : (AI.1 : ℝ) ≤ (AI.2 : ℝ) := hA.1.trans hA.2
    exact_mod_cast this
  have hd1_pos : 0 < AI.2 + xI.1 := by omega
  have hd2_pos : 0 < AI.1 + xI.2 := by omega
  have hAx_pos : 0 < A + x := by
    have h1 : (0 : ℝ) < (AI.1 : ℝ) + (xI.1 : ℝ) := by exact_mod_cast hsum
    have h2 : (AI.1 : ℝ) + (xI.1 : ℝ) ≤ (ivScale : ℝ) * (A + x) := by linarith
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 h2) hS.le
  have hxR0 : (0 : ℝ) ≤ (xI.1 : ℝ) := by exact_mod_cast hx0
  have hAR0 : (0 : ℝ) ≤ (AI.1 : ℝ) := by exact_mod_cast hA0
  constructor
  · have h1 := mul_ediv_le_int (ivScale * xI.1) hd1_pos
    have hd1R : (0 : ℝ) < ((AI.2 + xI.1 : ℤ) : ℝ) := by exact_mod_cast hd1_pos
    have h2 : ((AI.2 + xI.1 : ℤ) : ℝ) *
        ((((ivScale * xI.1) / (AI.2 + xI.1) : ℤ) : ℝ) * (A + x)) ≤
        ((AI.2 + xI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * x) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hAx_pos.le
      have hcross : ((ivScale * xI.1 : ℤ) : ℝ) * (A + x) ≤
          ((AI.2 + xI.1 : ℤ) : ℝ) * ((ivScale : ℝ) * x) := by
        push_cast
        have hx_nn : 0 ≤ x := by nlinarith [hx.1]
        have hA_nn : 0 ≤ A := by nlinarith [hA.1]
        nlinarith [hx.1, hA.2, mul_nonneg hxR0 hA_nn]
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd1R
    dsimp only
    rw [← mul_div_assoc, le_div_iff₀ hAx_pos]
    exact h3
  · have h1 := le_mul_cdivZ (ivScale * xI.2) hd2_pos
    have hd2R : (0 : ℝ) < ((AI.1 + xI.2 : ℤ) : ℝ) := by exact_mod_cast hd2_pos
    have h2 : ((AI.1 + xI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * x) ≤
        ((AI.1 + xI.2 : ℤ) : ℝ) *
          ((cdivZ (ivScale * xI.2) (AI.1 + xI.2) : ℝ) * (A + x)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hAx_pos.le
      have hcross : ((AI.1 + xI.2 : ℤ) : ℝ) * ((ivScale : ℝ) * x) ≤
          ((ivScale * xI.2 : ℤ) : ℝ) * (A + x) := by
        push_cast
        have hx_nn : 0 ≤ x := by nlinarith [hx.1]
        nlinarith [hx.2, hA.1, mul_nonneg hAR0 hx_nn]
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd2R
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ hAx_pos]
    exact h3

theorem inIv_fracLin {AI BI uI : Iv} {A B u : ℝ}
    (hA0 : 0 ≤ AI.1) (hB0 : 0 ≤ BI.1) (hu0 : 0 < uI.1)
    (hA : inIv AI A) (hB : inIv BI B) (hu : inIv uI u) :
    inIv (ivFracLin AI BI uI) ((A + u) / (B + u)) := by
  unfold inIv ivFracLin at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  have hAI_le : AI.1 ≤ AI.2 := by exact_mod_cast (hA.1.trans hA.2)
  have hBI_le : BI.1 ≤ BI.2 := by exact_mod_cast (hB.1.trans hB.2)
  have huI_le : uI.1 ≤ uI.2 := by exact_mod_cast (hu.1.trans hu.2)
  have hdL1 : 0 < BI.2 + uI.1 := by omega
  have hdL2 : 0 < BI.2 + uI.2 := by omega
  have hdU1 : 0 < BI.1 + uI.1 := by omega
  have hdU2 : 0 < BI.1 + uI.2 := by omega
  have hBu_pos : 0 < B + u := by
    have h1 : (0 : ℝ) < (BI.1 : ℝ) + (uI.1 : ℝ) := by exact_mod_cast hdU1
    have h2 : (BI.1 : ℝ) + (uI.1 : ℝ) ≤ (ivScale : ℝ) * (B + u) := by linarith
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 h2) hS.le
  set lo1 := (ivScale * (AI.1 + uI.1)) / (BI.2 + uI.1)
  set lo2 := (ivScale * (AI.1 + uI.2)) / (BI.2 + uI.2)
  set lo := min lo1 lo2
  set hi1 := cdivZ (ivScale * (AI.2 + uI.1)) (BI.1 + uI.1)
  set hi2 := cdivZ (ivScale * (AI.2 + uI.2)) (BI.1 + uI.2)
  set hi := max hi1 hi2
  have hlo_nn : 0 ≤ lo := le_min
    (Int.ediv_nonneg (mul_nonneg hS_int.le (by omega)) hdL1.le)
    (Int.ediv_nonneg (mul_nonneg hS_int.le (by omega)) hdL2.le)
  have hhi_nn : (0 : ℝ) ≤ (hi : ℝ) := by
    have h1 := le_mul_cdivZ (ivScale * (AI.2 + uI.1)) hdU1
    have h2 : (0 : ℝ) ≤ ((ivScale * (AI.2 + uI.1) : ℤ) : ℝ) := by
      have : 0 ≤ ivScale * (AI.2 + uI.1) := mul_nonneg hS_int.le (by omega)
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ (hi1 : ℝ) :=
      nonneg_of_mul_nonneg_right (h2.trans h1) (by exact_mod_cast hdU1)
    exact h3.trans (by exact_mod_cast le_max_left hi1 hi2)
  constructor
  · have hb1 := mul_ediv_le_int (ivScale * (AI.1 + uI.1)) hdL1
    have hb2 := mul_ediv_le_int (ivScale * (AI.1 + uI.2)) hdL2
    have hlo1 : (lo : ℝ) ≤ (lo1 : ℝ) := by exact_mod_cast min_le_left lo1 lo2
    have hlo2 : (lo : ℝ) ≤ (lo2 : ℝ) := by exact_mod_cast min_le_right lo1 lo2
    have hc1 : ((BI.2 + uI.1 : ℤ) : ℝ) * (lo : ℝ) ≤ ((ivScale * (AI.1 + uI.1) : ℤ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hlo1 (by exact_mod_cast hdL1.le)).trans hb1
    have hc2 : ((BI.2 + uI.2 : ℤ) : ℝ) * (lo : ℝ) ≤ ((ivScale * (AI.1 + uI.2) : ℤ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hlo2 (by exact_mod_cast hdL2.le)).trans hb2
    push_cast at hc1 hc2
    -- Affine interpolation in `U_s = ivScale * u ∈ [uI.1, uI.2]`
    have haff : ((BI.2 : ℝ) + (ivScale : ℝ) * u) * (lo : ℝ) ≤
        (ivScale : ℝ) * ((AI.1 : ℝ) + (ivScale : ℝ) * u) := by
      rcases eq_or_lt_of_le huI_le with heq | hlt
      · have hEqU : (ivScale : ℝ) * u = (uI.1 : ℝ) := by
          have : (uI.1 : ℝ) = (uI.2 : ℝ) := by exact_mod_cast heq
          linarith [hu.1, hu.2]
        rw [hEqU]; exact hc1
      · have hgap : (0 : ℝ) < (uI.2 : ℝ) - (uI.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
        have hcomb : ((uI.2 : ℝ) - (uI.1 : ℝ)) *
            ((ivScale : ℝ) * ((AI.1 : ℝ) + (ivScale : ℝ) * u) -
              ((BI.2 : ℝ) + (ivScale : ℝ) * u) * (lo : ℝ)) =
            ((uI.2 : ℝ) - (ivScale : ℝ) * u) *
              ((ivScale : ℝ) * ((AI.1 : ℝ) + (uI.1 : ℝ)) - ((BI.2 : ℝ) + (uI.1 : ℝ)) * (lo : ℝ)) +
            ((ivScale : ℝ) * u - (uI.1 : ℝ)) *
              ((ivScale : ℝ) * ((AI.1 : ℝ) + (uI.2 : ℝ)) - ((BI.2 : ℝ) + (uI.2 : ℝ)) * (lo : ℝ)) := by
          ring
        have hnn : 0 ≤ ((uI.2 : ℝ) - (uI.1 : ℝ)) *
            ((ivScale : ℝ) * ((AI.1 : ℝ) + (ivScale : ℝ) * u) -
              ((BI.2 : ℝ) + (ivScale : ℝ) * u) * (lo : ℝ)) := by
          rw [hcomb]
          exact add_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hc1]))
            (mul_nonneg (by linarith [hu.1]) (by linarith [hc2]))
        have := nonneg_of_mul_nonneg_right hnn hgap
        linarith
    have hloR_nn : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo_nn
    have hstep : (ivScale : ℝ) * (B + u) * (lo : ℝ) ≤
        (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) := by
      have t1 : (ivScale : ℝ) * (B + u) * (lo : ℝ) ≤ ((BI.2 : ℝ) + (ivScale : ℝ) * u) * (lo : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hB.2]) hloR_nn
      have t2 : (ivScale : ℝ) * ((AI.1 : ℝ) + (ivScale : ℝ) * u) ≤
          (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) :=
        mul_le_mul_of_nonneg_left (by linarith [hA.1]) hS.le
      linarith
    have hstep' := le_of_mul_le_mul_left (by linarith :
      (ivScale : ℝ) * ((lo : ℝ) * (B + u)) ≤ (ivScale : ℝ) * ((ivScale : ℝ) * (A + u))) hS
    change (lo : ℝ) ≤ (ivScale : ℝ) * ((A + u) / (B + u))
    rw [← mul_div_assoc, le_div_iff₀ hBu_pos]
    exact hstep'
  · have hb1 := le_mul_cdivZ (ivScale * (AI.2 + uI.1)) hdU1
    have hb2 := le_mul_cdivZ (ivScale * (AI.2 + uI.2)) hdU2
    have hhi1 : (hi1 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast le_max_left hi1 hi2
    have hhi2 : (hi2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast le_max_right hi1 hi2
    have hc1 : ((ivScale * (AI.2 + uI.1) : ℤ) : ℝ) ≤ ((BI.1 + uI.1 : ℤ) : ℝ) * (hi : ℝ) :=
      hb1.trans (mul_le_mul_of_nonneg_left hhi1 (by exact_mod_cast hdU1.le))
    have hc2 : ((ivScale * (AI.2 + uI.2) : ℤ) : ℝ) ≤ ((BI.1 + uI.2 : ℤ) : ℝ) * (hi : ℝ) :=
      hb2.trans (mul_le_mul_of_nonneg_left hhi2 (by exact_mod_cast hdU2.le))
    push_cast at hc1 hc2
    have haff : (ivScale : ℝ) * ((AI.2 : ℝ) + (ivScale : ℝ) * u) ≤
        ((BI.1 : ℝ) + (ivScale : ℝ) * u) * (hi : ℝ) := by
      rcases eq_or_lt_of_le huI_le with heq | hlt
      · have hEqU : (ivScale : ℝ) * u = (uI.1 : ℝ) := by
          have : (uI.1 : ℝ) = (uI.2 : ℝ) := by exact_mod_cast heq
          linarith [hu.1, hu.2]
        rw [hEqU]; exact hc1
      · have hgap : (0 : ℝ) < (uI.2 : ℝ) - (uI.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
        have hcomb : ((uI.2 : ℝ) - (uI.1 : ℝ)) *
            (((BI.1 : ℝ) + (ivScale : ℝ) * u) * (hi : ℝ) -
              (ivScale : ℝ) * ((AI.2 : ℝ) + (ivScale : ℝ) * u)) =
            ((uI.2 : ℝ) - (ivScale : ℝ) * u) *
              (((BI.1 : ℝ) + (uI.1 : ℝ)) * (hi : ℝ) - (ivScale : ℝ) * ((AI.2 : ℝ) + (uI.1 : ℝ))) +
            ((ivScale : ℝ) * u - (uI.1 : ℝ)) *
              (((BI.1 : ℝ) + (uI.2 : ℝ)) * (hi : ℝ) - (ivScale : ℝ) * ((AI.2 : ℝ) + (uI.2 : ℝ))) := by
          ring
        have hnn : 0 ≤ ((uI.2 : ℝ) - (uI.1 : ℝ)) *
            (((BI.1 : ℝ) + (ivScale : ℝ) * u) * (hi : ℝ) -
              (ivScale : ℝ) * ((AI.2 : ℝ) + (ivScale : ℝ) * u)) := by
          rw [hcomb]
          exact add_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hc1]))
            (mul_nonneg (by linarith [hu.1]) (by linarith [hc2]))
        have := nonneg_of_mul_nonneg_right hnn hgap
        linarith
    have hstep : (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) ≤
        (ivScale : ℝ) * (B + u) * (hi : ℝ) := by
      have t1 : (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) ≤
          (ivScale : ℝ) * ((AI.2 : ℝ) + (ivScale : ℝ) * u) :=
        mul_le_mul_of_nonneg_left (by linarith [hA.2]) hS.le
      have t2 : ((BI.1 : ℝ) + (ivScale : ℝ) * u) * (hi : ℝ) ≤ (ivScale : ℝ) * (B + u) * (hi : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hB.1]) hhi_nn
      linarith
    have hstep' := le_of_mul_le_mul_left (by linarith :
      (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) ≤ (ivScale : ℝ) * ((hi : ℝ) * (B + u))) hS
    change (ivScale : ℝ) * ((A + u) / (B + u)) ≤ (hi : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ hBu_pos]
    exact hstep'

/-- Single interval step propagating `(zI, JI)` along `case176StateMap` and `case176LogJacMat`,
returning `none` unless positivity side-conditions hold. -/
def ivStateJacStep (aI bI CI : Iv)
    (st : (Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :
    Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :=
  let zI := st.1
  let JI := st.2
  let uI := zI 0
  let vI := zI 1
  let wI := zI 2
  let bwI := ivMul bI wI
  let CvI := ivMul CI vI
  let abwI := ivAdd aI bwI
  let auI := ivAdd aI uI
  if 0 < uI.1 ∧ 0 ≤ abwI.1 ∧ 0 ≤ CvI.1 ∧ 0 ≤ bwI.1 ∧ 0 < auI.1 then
    let p1 := ivRatioSelf uI abwI
    let q1 := ivRatioSelf uI CvI
    let r0 := ivSub p1 q1
    let r1 := ivNeg (ivRatioSelf CvI uI)
    let r2 := ivRatioSelf bwI auI
    let nrow : Fin 3 → Iv := fun c =>
      ivAdd (ivAdd (ivMul r0 (JI 0 c)) (ivMul r1 (JI 1 c))) (ivMul r2 (JI 2 c))
    let nxtZ : Iv := ivFracLin abwI CvI uI
    some (![vI, wI, nxtZ], ![JI 1, JI 2, nrow])
  else
    none

def ivStateJacIter (aI bI CI : Iv) :
    ℕ → (Fin 3 → Iv) → Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv))
  | 0, zI₀ =>
      let idJ : Fin 3 → Fin 3 → Iv := fun r c => if r = c then (ivScale, ivScale) else (0, 0)
      some (zI₀, idJ)
  | m + 1, zI₀ =>
      match ivStateJacIter aI bI CI m zI₀ with
      | none => none
      | some st => ivStateJacStep aI bI CI st

theorem ivStateJacIter_sound {aI bI CI : Iv} {α β C : ℝ}
    (ha : inIv aI α) (hb : inIv bI β) (hC : inIv CI C) :
    ∀ (m : ℕ) (zI₀ : Fin 3 → Iv) (z₀ : Fin 3 → ℝ) (zI_m : Fin 3 → Iv) (JI_m : Fin 3 → Fin 3 → Iv),
      (∀ i, inIv (zI₀ i) (z₀ i)) →
      ivStateJacIter aI bI CI m zI₀ = some (zI_m, JI_m) →
      (∀ i, inIv (zI_m i) (((case176StateMap α β C)^[m] z₀) i)) ∧
      (∀ i j, inIv (JI_m i j) (case176LogJacMat α β C m z₀ i j))
  | 0, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter, Option.some.injEq, Prod.mk.injEq] at hiter
      rcases hiter with ⟨rfl, rfl⟩
      refine ⟨hz₀, fun i j => ?_⟩
      by_cases hij : i = j <;> simp [hij, case176LogJacMat, inIv]
  | m + 1, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter] at hiter
      cases hm_eq : ivStateJacIter aI bI CI m zI₀ with
      | none => rw [hm_eq] at hiter; simp at hiter
      | some st =>
        rw [hm_eq] at hiter
        obtain ⟨hz_m, hJ_m⟩ := ivStateJacIter_sound ha hb hC m zI₀ z₀ st.1 st.2 hz₀ hm_eq
        dsimp only [ivStateJacStep] at hiter
        split_ifs at hiter with hguard
        simp only [Option.some.injEq, Prod.mk.injEq] at hiter
        rcases hiter with ⟨rfl, rfl⟩
        rcases hguard with ⟨hu0, habw0, hCv0, hbw0, hau0⟩
        let zm := (case176StateMap α β C)^[m] z₀
        have huI : inIv (st.1 0) (zm 0) := hz_m 0
        have hvI : inIv (st.1 1) (zm 1) := hz_m 1
        have hwI : inIv (st.1 2) (zm 2) := hz_m 2
        have hbwI : inIv (ivMul bI (st.1 2)) (β * zm 2) := inIv_mul hb hwI
        have hCvI : inIv (ivMul CI (st.1 1)) (C * zm 1) := inIv_mul hC hvI
        have habwI : inIv (ivAdd aI (ivMul bI (st.1 2))) (α + β * zm 2) := inIv_add ha hbwI
        have hauI : inIv (ivAdd aI (st.1 0)) (α + zm 0) := inIv_add ha huI
        have hp1 : inIv (ivRatioSelf (st.1 0) (ivAdd aI (ivMul bI (st.1 2))))
            (zm 0 / ((α + β * zm 2) + zm 0)) :=
          inIv_ratioSelf hu0.le habw0 (by omega) huI habwI
        have hq1 : inIv (ivRatioSelf (st.1 0) (ivMul CI (st.1 1)))
            (zm 0 / (C * zm 1 + zm 0)) :=
          inIv_ratioSelf hu0.le hCv0 (by omega) huI hCvI
        have hr0 : inIv (ivSub (ivRatioSelf (st.1 0) (ivAdd aI (ivMul bI (st.1 2))))
            (ivRatioSelf (st.1 0) (ivMul CI (st.1 1))))
            (case176LogJacRow α β C zm 0) := by
          simpa [case176LogJacRow] using inIv_sub hp1 hq1
        have hr1 : inIv (ivNeg (ivRatioSelf (ivMul CI (st.1 1)) (st.1 0)))
            (case176LogJacRow α β C zm 1) := by
          have hq2 := inIv_ratioSelf hCv0 hu0.le (by omega) hCvI huI
          have hEqDen : zm 0 + C * zm 1 = C * zm 1 + zm 0 := add_comm _ _
          rw [hEqDen] at hq2
          simpa [case176LogJacRow] using inIv_neg hq2
        have hr2 : inIv (ivRatioSelf (ivMul bI (st.1 2)) (ivAdd aI (st.1 0)))
            (case176LogJacRow α β C zm 2) := by
          have hp3 := inIv_ratioSelf hbw0 hau0.le (by omega) hbwI hauI
          have hEqNum : (α + zm 0) + β * zm 2 = α + β * zm 2 + zm 0 := by ring
          rw [hEqNum] at hp3
          simpa [case176LogJacRow] using hp3
        have hnxtZ : inIv (ivFracLin (ivAdd aI (ivMul bI (st.1 2))) (ivMul CI (st.1 1)) (st.1 0))
            (case176Step α β C (zm 0) (zm 1) (zm 2)) := by
          simpa [case176Step] using inIv_fracLin habw0 hCv0 hu0 habwI hCvI huI
        refine ⟨?_, ?_⟩
        · intro i
          rw [Function.iterate_succ_apply']
          fin_cases i
          · exact hvI
          · exact hwI
          · exact hnxtZ
        · intro i c
          fin_cases i
          · exact hJ_m 1 c
          · exact hJ_m 2 c
          · dsimp [case176LogJacMat]
            exact inIv_add (inIv_add (inIv_mul hr0 (hJ_m 0 c)) (inIv_mul hr1 (hJ_m 1 c)))
              (inIv_mul hr2 (hJ_m 2 c))

def ratToIv (q : ℚ) : Iv :=
  ((ivScale * q.num) / q.den, cdivZ (ivScale * q.num) q.den)

theorem inIv_ratToIv (q : ℚ) : inIv (ratToIv q) (q : ℝ) := by
  unfold inIv ratToIv
  dsimp only
  have hden_pos : (0 : ℤ) < q.den := Nat.cast_pos.mpr q.pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have h1 := mul_ediv_le_int (ivScale * q.num) hden_pos
  have h2 := le_mul_cdivZ (ivScale * q.num) hden_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq, ← mul_div_assoc]
  constructor
  · rw [le_div_iff₀' hdenR]
    exact_mod_cast h1
  · rw [div_le_iff₀' hdenR]
    exact_mod_cast h2

def gridSubIv (LN UN : ℤ) (G : ℕ) (k : Fin G) : Iv :=
  (LN + ((k : ℤ) * (UN - LN)) / (G : ℤ),
    LN + cdivZ (((k : ℤ) + 1) * (UN - LN)) (G : ℤ))

theorem exists_gridSubIv_mem {L U : ℚ} (_hLU : L ≤ U) {G : ℕ} (hG : 1 ≤ G)
    {z : ℝ} (hzL : (L : ℝ) ≤ z) (hzU : z ≤ (U : ℝ)) :
    let LN := (ivScale * L.num) / (L.den : ℤ)
    let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
    ∃ k : Fin G, inIv (gridSubIv LN UN G k) z := by
  intro LN UN
  have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  have hLN : (LN : ℝ) ≤ (ivScale : ℝ) * z :=
    (inIv_ratToIv L).1.trans (mul_le_mul_of_nonneg_left hzL hS_pos.le)
  have hUN : (ivScale : ℝ) * z ≤ (UN : ℝ) :=
    (mul_le_mul_of_nonneg_left hzU hS_pos.le).trans (inIv_ratToIv U).2
  have hLN_UN : (LN : ℝ) ≤ (UN : ℝ) := hLN.trans hUN
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hG_int : (0 : ℤ) < (G : ℤ) := by exact_mod_cast hG
  let X := (ivScale : ℝ) * z
  let pt : ℕ → ℝ := fun r => (LN : ℝ) + (r : ℝ) * ((UN : ℝ) - (LN : ℝ)) / (G : ℝ)
  have hcover : ∀ r : ℕ, 1 ≤ r → X ≤ pt r → ∃ k : ℕ, k < r ∧ pt k ≤ X ∧ X ≤ pt (k + 1) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      intro hXr
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · refine ⟨0, by omega, ?_, hXr⟩
        dsimp [pt, X]; simpa using hLN
      · rcases le_total X (pt r) with hle | hge
        · obtain ⟨k, hkr, hk1, hk2⟩ := ih hr_pos hle
          exact ⟨k, by omega, hk1, hk2⟩
        · exact ⟨r, by omega, hge, hXr⟩
  have hXG : X ≤ pt G := by
    dsimp [pt]
    rw [mul_div_cancel_left₀ _ hG_pos.ne']
    linarith
  obtain ⟨k_nat, hk_lt, hpt_lo, hpt_hi⟩ := hcover G hG hXG
  refine ⟨⟨k_nat, hk_lt⟩, ?_, ?_⟩
  · dsimp [gridSubIv]
    push_cast
    have hed := mul_ediv_le_int ((k_nat : ℤ) * (UN - LN)) hG_int
    push_cast at hed
    have hdiv : (((k_nat : ℤ) * (UN - LN) / (G : ℤ) : ℤ) : ℝ) ≤
        (k_nat : ℝ) * ((UN : ℝ) - (LN : ℝ)) / (G : ℝ) := by
      rw [le_div_iff₀' hG_pos]
      exact_mod_cast hed
    dsimp [pt] at hpt_lo
    linarith
  · dsimp [gridSubIv]
    push_cast
    have hcd := le_mul_cdivZ (((k_nat : ℤ) + 1) * (UN - LN)) hG_int
    push_cast at hcd
    have hdiv : ((k_nat : ℝ) + 1) * ((UN : ℝ) - (LN : ℝ)) / (G : ℝ) ≤
        (cdivZ (((k_nat : ℤ) + 1) * (UN - LN)) (G : ℤ) : ℝ) := by
      rw [div_le_iff₀' hG_pos]
      exact_mod_cast hcd
    dsimp [pt] at hpt_hi
    push_cast at hpt_hi
    linarith

def checkCellContraction (aI bI CI : Iv) (m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ)
    (zI₀ : Fin 3 → Iv) : Bool :=
  match ivStateJacIter aI bI CI m zI₀ with
  | none => false
  | some (_, JI) =>
      decide (∀ r : Fin 3,
        (((ivAbsHi (JI r 0) * w 0 + ivAbsHi (JI r 1) * w 1 + ivAbsHi (JI r 2) * w 2 : ℤ) : ℚ) /
          ((ivScale * w r : ℤ) : ℚ)) ≤ κ)

def checkLogJacobianGrid (α β C L U : ℚ) (G m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ) : Bool :=
  let aI := ratToIv α
  let bI := ratToIv β
  let CI := ratToIv C
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  decide (1 ≤ G ∧ 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2) &&
  (List.finRange G).all fun i =>
    (List.finRange G).all fun j =>
      (List.finRange G).all fun k =>
        checkCellContraction aI bI CI m w κ
          ![gridSubIv LN UN G i, gridSubIv LN UN G j, gridSubIv LN UN G k]

theorem log_jacobian_grid_sound {α β C L U : ℚ} {G m : ℕ} {w : Fin 3 → ℤ} {κ : ℚ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C) (hL : 0 < L) (hLU : L ≤ U)
    (hchk : checkLogJacobianGrid α β C L U G m w κ = true) :
    ∀ u : Fin 3 → ℝ, (∀ i, Real.log (L : ℝ) ≤ u i ∧ u i ≤ Real.log (U : ℝ)) →
    ∀ i : Fin 3,
      (∑ j : Fin 3,
        |(fderiv ℝ
          (fun y : Fin 3 → ℝ =>
            Real.log (((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[m]
              (fun k => Real.exp (y k))) i)) u)
          (Pi.single j 1)| * (w j : ℝ)) / (w i : ℝ) ≤ (κ : ℝ) := by
  unfold checkLogJacobianGrid at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
  rcases hchk with ⟨hmeta_dec, hcells⟩
  obtain ⟨hG, hw0, hw1, hw2⟩ := of_decide_eq_true hmeta_dec
  have hw_pos : ∀ r : Fin 3, (0 : ℝ) < (w r : ℝ) := by
    intro r; fin_cases r <;> exact_mod_cast ‹_›
  intro u hu i
  let z₀ : Fin 3 → ℝ := fun r => Real.exp (u r)
  have hz_box : ∀ r : Fin 3, (L : ℝ) ≤ z₀ r ∧ z₀ r ≤ (U : ℝ) := by
    intro r
    obtain ⟨h1, h2⟩ := hu r
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hUR : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hLR (by exact_mod_cast hLU)
    exact ⟨by simpa [z₀, Real.exp_log hLR] using Real.exp_le_exp.mpr h1,
      by simpa [z₀, Real.exp_log hUR] using Real.exp_le_exp.mpr h2⟩
  obtain ⟨i0, hi0⟩ := exists_gridSubIv_mem hLU hG (hz_box 0).1 (hz_box 0).2
  obtain ⟨j0, hj0⟩ := exists_gridSubIv_mem hLU hG (hz_box 1).1 (hz_box 1).2
  obtain ⟨k0, hk0⟩ := exists_gridSubIv_mem hLU hG (hz_box 2).1 (hz_box 2).2
  have hcell := hcells i0 j0 k0
  unfold checkCellContraction at hcell
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  let zI₀ : Fin 3 → Iv := ![gridSubIv LN UN G i0, gridSubIv LN UN G j0, gridSubIv LN UN G k0]
  cases hiter : ivStateJacIter (ratToIv α) (ratToIv β) (ratToIv C) m zI₀ with
  | none =>
    change (match ivStateJacIter (ratToIv α) (ratToIv β) (ratToIv C) m zI₀ with
      | none => false
      | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell; simp at hcell
  | some st =>
    change (match ivStateJacIter (ratToIv α) (ratToIv β) (ratToIv C) m zI₀ with
      | none => false
      | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell
    have hrowQ := (of_decide_eq_true hcell) i
    have hzI₀_mem : ∀ r : Fin 3, inIv (zI₀ r) (z₀ r) := by
      intro r; fin_cases r
      · exact hi0
      · exact hj0
      · exact hk0
    obtain ⟨_, hJI_mem⟩ := ivStateJacIter_sound (inIv_ratToIv α) (inIv_ratToIv β) (inIv_ratToIv C)
      m zI₀ z₀ st.1 st.2 hzI₀_mem hiter
    have hαR : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
    have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hfderiv_eq : ∀ j : Fin 3,
        (fderiv ℝ (fun y : Fin 3 → ℝ =>
          Real.log (((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[m]
            (fun k => Real.exp (y k))) i)) u) (Pi.single j 1) =
        case176LogJacMat (α : ℝ) (β : ℝ) (C : ℝ) m z₀ i j :=
      fun j => fderiv_case176_log_iterate_single hαR hβR hCR m u i j
    have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have habs0 := inIv_abs_le (hJI_mem i 0)
    have habs1 := inIv_abs_le (hJI_mem i 1)
    have habs2 := inIv_abs_le (hJI_mem i 2)
    have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := (hw_pos 0).le
    have hw1_nn : (0 : ℝ) ≤ (w 1 : ℝ) := (hw_pos 1).le
    have hw2_nn : (0 : ℝ) ≤ (w 2 : ℝ) := (hw_pos 2).le
    have hsum_le : (ivScale : ℝ) *
        (∑ j : Fin 3, |case176LogJacMat (α : ℝ) (β : ℝ) (C : ℝ) m z₀ i j| * (w j : ℝ)) ≤
        (ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
        (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
        (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ) := by
      rw [Fin.sum_univ_three]
      nlinarith [mul_le_mul_of_nonneg_right habs0 hw0_nn,
        mul_le_mul_of_nonneg_right habs1 hw1_nn,
        mul_le_mul_of_nonneg_right habs2 hw2_nn]
    have hrowR :
        ((ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
          (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
          (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ)) /
          ((ivScale : ℝ) * (w i : ℝ)) ≤ (κ : ℝ) := by
      exact_mod_cast hrowQ
    simp_rw [hfderiv_eq]
    calc
      (∑ j : Fin 3, |case176LogJacMat (α : ℝ) (β : ℝ) (C : ℝ) m z₀ i j| * (w j : ℝ)) / (w i : ℝ)
        = ((ivScale : ℝ) *
            (∑ j : Fin 3, |case176LogJacMat (α : ℝ) (β : ℝ) (C : ℝ) m z₀ i j| * (w j : ℝ))) /
            ((ivScale : ℝ) * (w i : ℝ)) := by
            rw [mul_div_mul_left _ _ hS_pos.ne']
      _ ≤ ((ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
            (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
            (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ)) /
            ((ivScale : ℝ) * (w i : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (mul_pos hS_pos (hw_pos i)).le
      _ ≤ (κ : ℝ) := hrowR

/-! ## 7. Master Rational Certificate Wrapper & All Four Off-Segment / `β > 1` Benchmarks -/

/-- Master theorem turning a verified rational stage chain + `D(T^6)_log` grid check into
full global asymptotic stability (unique equilibrium, Lyapunov stability, global attractivity,
and geometric convergence rate `κ^{1/6}`) for scalar sequences `x : ℕ → ℝ`. -/
theorem certified_case176_gas
    (α β C l₀ s₀ l_f s_f κ : ℚ) (stages : List (ℚ × ℚ)) (G : ℕ) (w : Fin 3 → ℤ)
    (hα : 0 ≤ α) (hβ : 0 < β) (hC : 0 < C)
    (hl₀ : (l₀ : ℝ) ≤ variantLower (α : ℝ) (β : ℝ) (C : ℝ))
    (hs₀ : variantUpper (α : ℝ) (β : ℝ) (C : ℝ) ≤ (s₀ : ℝ))
    (hl_f_pos : 0 < l_f)
    (h_eq_in : (l_f : ℝ) < case176Equilibrium (α : ℝ) (β : ℝ) (C : ℝ) ∧
      case176Equilibrium (α : ℝ) (β : ℝ) (C : ℝ) < (s_f : ℝ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hw_pos : ∀ i, 0 < w i)
    (hhead : stages.head? = some (l₀, s₀))
    (hlast : stages.getLast? = some (l_f, s_f))
    (hchain : checkStageChain α β C stages = true)
    (hgrid : checkLogJacobianGrid α β C l_f s_f G 6 w κ = true) :
    let xbar := case176Equilibrium (α : ℝ) (β : ℝ) (C : ℝ)
    (∀ c : ℝ, 0 < c →
      (c = ((α : ℝ) + (β : ℝ) * c + c) / ((C : ℝ) * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = ((α : ℝ) + (β : ℝ) * x (n + 2) + x n) / ((C : ℝ) * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = ((α : ℝ) + (β : ℝ) * x (n + 2) + x n) / ((C : ℝ) * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * ((κ : ℝ) ^ ((1 : ℝ) / 6)) ^ n) := by
  intro xbar
  have hαR : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hl_fR : (0 : ℝ) < (l_f : ℝ) := by exact_mod_cast hl_f_pos
  have hls_f : l_f ≤ s_f := by
    have : (l_f : ℝ) < (s_f : ℝ) := lt_trans h_eq_in.1 h_eq_in.2
    exact_mod_cast this.le
  have habsorb_state : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3,
        (l_f : ℝ) ≤ ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) i ∧
        ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) i ≤ (s_f : ℝ) := by
    intro z₀ hz₀
    let xseq : ℕ → ℝ := fun n => ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 0
    have hxseq_iter : ∀ n : ℕ,
        (case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀ = ![xseq n, xseq (n + 1), xseq (n + 2)] := by
      intro n
      have h1 : xseq (n + 1) = ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 1 := by
        show ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n + 1] z₀) 0 =
          ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 1
        rw [Function.iterate_succ_apply']
        rfl
      have h2 : xseq (n + 2) = ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 2 := by
        show ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[(n + 1) + 1] z₀) 0 =
          ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rfl
      ext i; fin_cases i
      · rfl
      · exact h1.symm
      · exact h2.symm
    have hx_orbit : IsPositiveCase176Orbit (α : ℝ) (β : ℝ) (C : ℝ) xseq := by
      refine ⟨fun n => iterate_pos_octant (case176StateMap_pos hαR hβR hCR) n z₀ hz₀ 0, fun n => ?_⟩
      have h3 : xseq (n + 3) = ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n + 1] z₀) 2 := by
        have := congrFun (hxseq_iter (n + 1)) 2
        simpa [Nat.add_assoc] using this.symm
      rw [h3, Function.iterate_succ_apply', hxseq_iter n]
      rfl
    have hinit_box : ∃ N, ∀ n ≥ N, (l₀ : ℝ) ≤ xseq n ∧ xseq n ≤ (s₀ : ℝ) := by
      refine ⟨11, fun n hn => ?_⟩
      obtain ⟨b1, b2⟩ := variant_compact_absorbing_box hαR hβR hCR hx_orbit n hn
      exact ⟨hl₀.trans b1, b2.trans hs₀⟩
    obtain ⟨N', hN'⟩ := stage_chain_sound hC stages l₀ s₀ l_f s_f hhead hlast hchain hx_orbit hinit_box
    refine ⟨N', fun n hn i => ?_⟩
    rw [hxseq_iter n]
    fin_cases i
    · exact hN' n hn
    · exact hN' (n + 1) (by omega)
    · exact hN' (n + 2) (by omega)
  have hjac := log_jacobian_grid_sound hα hβ hC hl_f_pos hls_f hgrid
  have hwR : ∀ i : Fin 3, (0 : ℝ) < (w i : ℝ) := fun i => by exact_mod_cast hw_pos i
  have hκ0R : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ0
  have hκ1R : (κ : ℝ) < 1 := by exact_mod_cast hκ1
  obtain ⟨hglobal, hlyap⟩ := eventual_log_box_jacobian_gas
    (T := case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))
    (xbar := xbar) (L := (l_f : ℝ)) (U := (s_f : ℝ)) (κ := (κ : ℝ)) (m := 6)
    (w := fun i => (w i : ℝ))
    hl_fR h_eq_in.1 h_eq_in.2 (by norm_num) hκ0R hκ1R hwR
    (case176StateMap_pos hαR hβR hCR)
    (case176StateMap_contDiffOn hCR)
    (case176StateMap_fixed hαR hβR hCR)
    habsorb_state hjac
  refine ⟨fun c hc => case176Equilibrium_iff hαR hβR hCR c hc, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨δ, hδ_pos, fun x hpos hrec d0 d1 d2 n => ?_⟩
    have hx_orb : IsPositiveCase176Orbit (α : ℝ) (β : ℝ) (C : ℝ) x := ⟨hpos, hrec⟩
    let z₀ : Fin 3 → ℝ := ![x 0, x 1, x 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> exact hpos _
    have hz₀_close : ∀ i, |z₀ i - xbar| < δ := by
      intro i; fin_cases i
      · exact d0
      · exact d1
      · exact d2
    have hout := hδ z₀ hz₀_pos hz₀_close n 0
    rw [case176StateMap_orbit_iterate hx_orb n] at hout
    exact hout
  · intro x hpos hrec
    have hx_orb : IsPositiveCase176Orbit (α : ℝ) (β : ℝ) (C : ℝ) x := ⟨hpos, hrec⟩
    let z₀ : Fin 3 → ℝ := ![x 0, x 1, x 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> exact hpos _
    obtain ⟨htend, C₀, hC₀, N₁, hrate⟩ := hglobal z₀ hz₀_pos
    refine ⟨?_, C₀, hC₀, N₁, fun n hn => ?_⟩
    · have h0 := (tendsto_pi_nhds.mp htend) 0
      have hEqSeq : (fun n => ((case176StateMap (α : ℝ) (β : ℝ) (C : ℝ))^[n] z₀) 0) = x := by
        ext n; rw [case176StateMap_orbit_iterate hx_orb n]; rfl
      rwa [hEqSeq] at h0
    · have hb := hrate n hn 0
      rw [case176StateMap_orbit_iterate hx_orb n] at hb
      simpa using hb

/-! ### Explicit Stage Chains & Certified Benchmarks -/

def bm1Stages : List (ℚ × ℚ) := [
  (18/497, 497/25), (1/8, 153/10), (1/4, 87/10), (11/25, 51/10), (17/25, 17/5),
  (47/50, 51/20), (119/100, 54/25), (69/50, 49/25), (3/2, 37/20), (63/40, 357/200)
]

def bm2Stages : List (ℚ × ℚ) := [
  (3/44, 33/2), (21/100, 93/10), (41/100, 5), (17/25, 3),
  (49/50, 11/5), (61/50, 93/50), (69/50, 171/100), (147/100, 41/25)
]

def bm3Stages : List (ℚ × ℚ) := [
  (9/388, 97/2), (3/40, 97/2), (27/200, 173/5), (43/200, 108/5), (13/40, 141/10),
  (47/100, 48/5), (13/20, 69/10), (43/50, 26/5), (11/10, 41/10), (34/25, 7/2),
  (8/5, 31/10), (179/100, 143/50), (193/100, 27/10), (51/25, 259/100), (53/25, 251/100)
]

def bm4Stages : List (ℚ × ℚ) := [
  (2/87, 29), (1/20, 29), (7/100, 2877/100), (21/250, 26), (97/1000, 23),
  (111/1000, 101/5), (63/500, 89/5), (71/500, 157/10), (4/25, 139/10), (9/50, 123/10),
  (201/1000, 11), (223/1000, 49/5), (247/1000, 44/5), (34/125, 159/20), (149/500, 36/5),
  (163/500, 131/20), (71/200, 6), (77/200, 11/2), (209/500, 101/20), (9/20, 93/20),
  (97/200, 43/10), (13/25, 199/50), (279/500, 37/10), (299/500, 69/20), (319/500, 161/50),
  (17/25, 151/50), (18/25, 71/25), (191/250, 267/100), (81/100, 63/25), (171/200, 239/100),
  (9/10, 227/100), (189/200, 54/25), (99/100, 413/200), (207/200, 99/50), (539/500, 191/100),
  (559/500, 463/250), (577/500, 901/500), (237/200, 44/25), (607/500, 69/40), (619/500, 847/500),
  (63/50, 1667/1000), (32/25, 411/250), (649/500, 1623/1000), (657/500, 321/200),
  (1329/1000, 397/250)
]

theorem bm1_chain_ok : checkStageChain 2 (6/5) 1 bm1Stages = true := by decide +kernel
theorem bm1_grid_ok :
    checkLogJacobianGrid 2 (6/5) 1 (63/40) (357/200) 4 6 ![10, 9, 9] (29/50) = true := by
  decide +kernel

theorem bm2_chain_ok : checkStageChain 1 (3/2) 1 bm2Stages = true := by decide +kernel
theorem bm2_grid_ok :
    checkLogJacobianGrid 1 (3/2) 1 (147/100) (41/25) 4 6 ![10, 9, 9] (17/25) = true := by
  decide +kernel

theorem bm3_chain_ok : checkStageChain 5 (3/2) 1 bm3Stages = true := by decide +kernel
theorem bm3_grid_ok :
    checkLogJacobianGrid 5 (3/2) 1 (53/25) (251/100) 4 6 ![10, 10, 10] (19/25) = true := by
  decide +kernel

theorem bm4_chain_ok : checkStageChain 2 2 2 bm4Stages = true := by decide +kernel
theorem bm4_grid_ok :
    checkLogJacobianGrid 2 2 2 (1329/1000) (397/250) 4 6 ![10, 11, 12] (41/50) = true := by
  decide +kernel

theorem eq_bm1_val :
    case176Equilibrium (2 : ℝ) (6 / 5 : ℝ) (1 : ℝ) = (11 + Real.sqrt 521) / 20 := by
  unfold case176Equilibrium
  have hrad : ((6 / 5 : ℝ) + 1) ^ 2 + 4 * ((1 : ℝ) + 1) * 2 = (521 : ℝ) / 25 := by norm_num
  have hs25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, Real.sqrt_div (by norm_num), hs25]
  ring

theorem eq_bm2_val :
    case176Equilibrium (1 : ℝ) (3 / 2 : ℝ) (1 : ℝ) = (5 + Real.sqrt 57) / 8 := by
  unfold case176Equilibrium
  have hrad : ((3 / 2 : ℝ) + 1) ^ 2 + 4 * ((1 : ℝ) + 1) * 1 = (57 : ℝ) / 4 := by norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, Real.sqrt_div (by norm_num), hs4]
  ring

theorem eq_bm3_val :
    case176Equilibrium (5 : ℝ) (3 / 2 : ℝ) (1 : ℝ) = (5 + Real.sqrt 185) / 8 := by
  unfold case176Equilibrium
  have hrad : ((3 / 2 : ℝ) + 1) ^ 2 + 4 * ((1 : ℝ) + 1) * 5 = (185 : ℝ) / 4 := by norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, Real.sqrt_div (by norm_num), hs4]
  ring

theorem eq_bm4_val :
    case176Equilibrium (2 : ℝ) (2 : ℝ) (2 : ℝ) = (3 + Real.sqrt 33) / 6 := by
  unfold case176Equilibrium
  have hrad : ((2 : ℝ) + 1) ^ 2 + 4 * ((2 : ℝ) + 1) * 2 = (33 : ℝ) := by norm_num
  rw [hrad]
  ring

theorem benchmark_2_6div5_1_gas :
    let xbar := (11 + Real.sqrt 521) / 20
    (∀ c : ℝ, 0 < c → (c = (2 + (6 / 5 : ℝ) * c + c) / (1 * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + (6 / 5 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + (6 / 5 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((29 : ℝ) / 50) ^ ((1 : ℝ) / 6)) ^ n) := by
  have h := certified_case176_gas 2 (6/5) 1 (18/497) (497/25) (63/40) (357/200) (29/50)
    bm1Stages 4 ![10, 9, 9]
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold variantLower variantUpper variantDmin; norm_num)
    (by unfold variantUpper variantDmin; norm_num)
    (by norm_num)
    (by
      rw [show ((2 : ℚ) : ℝ) = 2 by norm_num, show ((6 / 5 : ℚ) : ℝ) = 6 / 5 by norm_num,
        show ((1 : ℚ) : ℝ) = 1 by norm_num, eq_bm1_val]
      have hs1 : (22 : ℝ) < Real.sqrt 521 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : Real.sqrt 521 < (247 / 10 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 247 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      push_cast; constructor <;> linarith)
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl bm1_chain_ok bm1_grid_ok
  simpa [eq_bm1_val] using h

theorem benchmark_1_3div2_1_gas :
    let xbar := (5 + Real.sqrt 57) / 8
    (∀ c : ℝ, 0 < c → (c = (1 + (3 / 2 : ℝ) * c + c) / (1 * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (1 + (3 / 2 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (1 + (3 / 2 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((17 : ℝ) / 25) ^ ((1 : ℝ) / 6)) ^ n) := by
  have h := certified_case176_gas 1 (3/2) 1 (3/44) (33/2) (147/100) (41/25) (17/25)
    bm2Stages 4 ![10, 9, 9]
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold variantLower variantUpper variantDmin; norm_num)
    (by unfold variantUpper variantDmin; norm_num)
    (by norm_num)
    (by
      rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, show ((3 / 2 : ℚ) : ℝ) = 3 / 2 by norm_num, eq_bm2_val]
      have hs1 : (7 : ℝ) < Real.sqrt 57 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : Real.sqrt 57 < (8 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      -- check (5 + 7)/8 = 1.5 > 1.47, (5 + 8)/8 = 1.625 < 1.64 = 41/25!
      push_cast; constructor <;> linarith)
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl bm2_chain_ok bm2_grid_ok
  simpa [eq_bm2_val] using h

theorem benchmark_5_3div2_1_gas :
    let xbar := (5 + Real.sqrt 185) / 8
    (∀ c : ℝ, 0 < c → (c = (5 + (3 / 2 : ℝ) * c + c) / (1 * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (5 + (3 / 2 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (5 + (3 / 2 : ℝ) * x (n + 2) + x n) / (1 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((19 : ℝ) / 25) ^ ((1 : ℝ) / 6)) ^ n) := by
  have h := certified_case176_gas 5 (3/2) 1 (9/388) (97/2) (53/25) (251/100) (19/25)
    bm3Stages 4 ![10, 10, 10]
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold variantLower variantUpper variantDmin; norm_num)
    (by unfold variantUpper variantDmin; norm_num)
    (by norm_num)
    (by
      rw [show ((5 : ℚ) : ℝ) = 5 by norm_num, show ((3 / 2 : ℚ) : ℝ) = 3 / 2 by norm_num,
        show ((1 : ℚ) : ℝ) = 1 by norm_num, eq_bm3_val]
      have hs1 : (13 : ℝ) < Real.sqrt 185 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : Real.sqrt 185 < (14 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      push_cast; constructor <;> linarith)
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl bm3_chain_ok bm3_grid_ok
  simpa [eq_bm3_val] using h

theorem benchmark_2_2_2_gas :
    let xbar := (3 + Real.sqrt 33) / 6
    (∀ c : ℝ, 0 < c → (c = (2 + 2 * c + c) / (2 * c + c) ↔ c = xbar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + 2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      |x 0 - xbar| < δ → |x 1 - xbar| < δ → |x 2 - xbar| < δ → ∀ n, |x n - xbar| < ε) ∧
    (∀ x : ℕ → ℝ, (∀ n, 0 < x n) →
      (∀ n, x (n + 3) = (2 + 2 * x (n + 2) + x n) / (2 * x (n + 1) + x n)) →
      Tendsto x atTop (𝓝 xbar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |x n - xbar| ≤ C₀ * (((41 : ℝ) / 50) ^ ((1 : ℝ) / 6)) ^ n) := by
  have h := certified_case176_gas 2 2 2 (2/87) 29 (1329/1000) (397/250) (41/50)
    bm4Stages 4 ![10, 11, 12]
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold variantLower variantUpper variantDmin; norm_num)
    (by unfold variantUpper variantDmin; norm_num)
    (by norm_num)
    (by
      rw [show ((2 : ℚ) : ℝ) = 2 by norm_num, eq_bm4_val]
      have hs1 : (5 : ℝ) < Real.sqrt 33 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : Real.sqrt 33 < (6 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      push_cast; constructor <;> linarith)
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl bm4_chain_ok bm4_grid_ok
  simpa [eq_bm4_val] using h

end Case176GlobalAttractor
