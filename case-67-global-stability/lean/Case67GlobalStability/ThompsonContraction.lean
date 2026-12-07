/-
# Eventual Log-Box Contraction & Certified `m = 8` Thompson Contraction at `(A, p) = (3/5, 3/5)`

This module establishes:
1. **Universal Simplex-Difference Companion Log-Jacobian & Eventual Convex Log-Box Contraction:**
   In logarithmic coordinates `u_i = ln z_i` (isometric to Thompson's part metric `d_T` on `(0, ∞)³`,
   B. Lemmens & R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Univ. Press, 2012,
   Proposition 2.2.1, p. 35), if every positive orbit of `T : (0, ∞)³ → (0, ∞)³` eventually enters
   `[L, U]³` (`0 < L < x̄ < U`, **without** requiring forward invariance `T([L, U]³) ⊆ [L, U]³`) and
   `sup_{u ∈ [ln L, ln U]³} ‖D(T^[m])_log(u)‖_{∞, w} ≤ κ < 1`, then `(x̄, x̄, x̄)` is globally
   asymptotically stable at geometric rate `κ^{1/m}` and Lyapunov stable.
2. **Failure of Both Analytic Envelope Criteria at `(A, p) = (3/5, 3/5)` (`x̄ = 1`):**
   At `(A, p) = (3/5, 3/5)`, `u_* = 8/5` violates the negative-Schwarzian slope condition
   (`832/125 > 4096/625`), and the three-piece quadratic criterion has strictly positive
   discriminant `6208/15625 > 0` with both root-exclusion inequalities false.
3. **Kernel-Checked Box Tightening & `m = 8` Weighted Thompson Contraction (`0 native_decide`):**
   Combining 45 monotone `ψ` scalar steps (`[27/272, 49/9] → [527/1000, 899/500]`) with 23
   Mean-Value `T^7` + `ψ` stages shrinks the absorbing box to `[239/250, 261/250]`, where outward
   integer-scaled (`S = 10^6`) interval arithmetic over `4³ = 64` subboxes with weights
   `w = (10, 8, 9)` certifies `sup ‖D(T^8)_log‖_{∞, w} ≤ 47/50 < 1` via `decide +kernel`, proving
   unconditional global asymptotic stability for all nonnegative initial conditions at `(3/5, 3/5)`.
-/
import Case67GlobalStability.SchwarzianCriteria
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

namespace Case67GlobalStability

open Filter Set
open scoped Topology BigOperators

/-! ## 1. Weighted `ℓ_∞` Norm & Eventual Convex Log-Box Contraction Principle -/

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

theorem abs_sub_le_mul_abs_log_sub {U x y : ℝ}
    (hx0 : 0 < x) (hxU : x ≤ U) (hy0 : 0 < y) (hyU : y ≤ U) :
    |x - y| ≤ U * |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · have hexp := Real.add_one_le_exp (Real.log x - Real.log y)
    rw [Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0, le_div_iff₀ hy0] at hexp
    have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith
  · have hexp := Real.add_one_le_exp (Real.log y - Real.log x)
    rw [Real.exp_sub, Real.exp_log hy0, Real.exp_log hx0, le_div_iff₀ hx0] at hexp
    have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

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

abbrev projCLM (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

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
    rw [Function.iterate_succ' T j]
    exact hcont.comp ih fun z hz => iterate_pos_octant hpos j z hz

/-- **Eventual Convex Log-Box Contraction Principle — Weighted Log-Lipschitz Form:** -/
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
  · intro z₀ hz₀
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
    let ρ : ℝ := κ ^ ((1 : ℝ) / (m : ℝ))
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hκ0 _
    have hρ_lt1 : ρ < 1 := by
      rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
      · rw [show ρ = (0 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) from rfl,
          Real.zero_rpow (one_div_ne_zero hm_pos_real.ne')]
        exact zero_lt_one
      · exact Real.rpow_lt_one hκ0 hκ1 (by positivity)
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
          rw [zero_pow (by omega), zero_mul] at h1
          exact h1
        have hu_eq : u n i = ubar i := by
          have hle := abs_le_mul_wInfNorm hw (u n - ubar) i
          have : |u n i - ubar i| ≤ 0 :=
            hle.trans (mul_nonpos_of_nonneg_of_nonpos (hw i).le hzero_norm)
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
          rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0,
            one_div_mul_cancel hm_pos_real.ne', Real.rpow_one]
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
        obtain ⟨hznL, hznU⟩ := hN₀ n (by omega) i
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
  · intro ε hε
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
      rw [iterate_fixed heq j, dist_pi_lt_iff hη_pos] at hout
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
      DifferentiableAt ℝ (fun y => G y i) p :=
    fun p hp => (projCLM i).differentiableAt.comp p (hdiff p hp)
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => G (γ s) i) ((fderiv ℝ (fun y => G y i) (γ t)) (u - v)) t :=
    fun t ht => (hGi_diff (γ t) (hγ_box t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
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
    rw [Function.iterate_succ' T m]
    exact (hdiff _ (iterate_pos_octant hpos m z hz)).comp z (ih z hz)

/-- **Eventual Convex Log-Box Contraction Principle — `C¹` Log-Jacobian Form:** -/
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
    have hstep_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => (T^[m] z) i)
        (fun k => Real.exp (p k)) :=
      (projCLM i).differentiableAt.comp (fun k => Real.exp (p k)) hTm_diff
    have hcoord_diff : DifferentiableAt ℝ (fun y => (T^[m] (fun k => Real.exp (y k))) i) p := by
      exact hstep_diff.comp p hexp_diff
    have hpos_i : (T^[m] (fun k => Real.exp (p k))) i ≠ 0 :=
      (iterate_pos_octant hpos m _ (fun k => Real.exp_pos (p k)) i).ne'
    exact hcoord_diff.log hpos_i
  have hlip := wInfNorm_lipschitz_of_fderiv_bound (G := G)
    (a := Real.log L) (b := Real.log U) hw (fun p _ => hdiffG p) hjac
  exact eventual_log_box_lipschitz_gas hL hLx hxU hm hκ0 hκ1 hw hpos hc1.continuousOn heq
    habsorb hlip

/-! ## 2. State Map, Euclidean Chain Rule, and Log-Jacobian Chain Rule for Equation #67 -/

/-- State-space companion map `T(z_0, z_1, z_2) = (z_1, z_2, (p + z_2) / (A + z_0))`. -/
def case67StateMap (p A : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1, z 2, (p + z 2) / (A + z 0)]

theorem case67StateMap_pos {p A : ℝ} (hp : 0 < p) (hA : 0 < A)
    (z : Fin 3 → ℝ) (hz : ∀ i, 0 < z i) : ∀ i, 0 < case67StateMap p A z i := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 2
  · dsimp [case67StateMap]
    have h0 := hz 0; have h2 := hz 2
    positivity

theorem case67StateMap_contDiffOn {p A : ℝ} (hA : 0 < A) :
    ContDiffOn ℝ 1 (case67StateMap p A) {z | ∀ i, 0 < z i} := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact (projCLM 1).contDiff.contDiffOn
  · exact (projCLM 2).contDiff.contDiffOn
  · dsimp [case67StateMap]
    have hc0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 0) {z | ∀ i, 0 < z i} :=
      (projCLM 0).contDiff.contDiffOn
    have hc2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ => z 2) {z | ∀ i, 0 < z i} :=
      (projCLM 2).contDiff.contDiffOn
    exact (contDiffOn_const.add hc2).div (contDiffOn_const.add hc0) fun z hz => by
      have h0 := hz 0
      exact (by positivity : 0 < A + z 0).ne'

theorem case67StateMap_fixed {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    case67StateMap p A (fun _ => case67Eq p A) = fun _ => case67Eq p A := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp [case67StateMap]
    exact case67Eq_fixed hp hA

theorem case67StateMap_orbit_iterate {p A : ℝ} {x : ℕ → ℝ}
    (hrec : ∀ n, x (n + 3) = (p + x (n + 2)) / (A + x n)) (n : ℕ) :
    (case67StateMap p A)^[n] ![x 0, x 1, x 2] = ![x n, x (n + 1), x (n + 2)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [case67StateMap, hrec n, Nat.add_assoc]

/-- Exact `m`-step Euclidean Jacobian matrix `D(T^[m])(z)` on `(0, ∞)³`. -/
def case67EucJacMat (p A : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ
  | 0, _ => fun i j => if i = j then 1 else 0
  | m + 1, z =>
      let zm := (case67StateMap p A)^[m] z
      let d0 := -((p + zm 2) / (A + zm 0) ^ 2)
      let d2 := 1 / (A + zm 0)
      let D := case67EucJacMat p A m z
      ![D 1, D 2, fun c => d0 * D 0 c + d2 * D 2 c]

theorem hasFDerivAt_case67_step {p A : ℝ} (hA : 0 < A)
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    HasFDerivAt (fun y : Fin 3 → ℝ => (p + y 2) / (A + y 0))
      (rowCLM ![-((p + w 2) / (A + w 0) ^ 2), 0, 1 / (A + w 0)]) w := by
  have hw0 := hw 0
  have hden : A + w 0 ≠ 0 := (by linarith : 0 < A + w 0).ne'
  have hfN : HasFDerivAt (fun y : Fin 3 → ℝ => p + y 2) (projCLM 2) w :=
    ((projCLM 2).hasFDerivAt (x := w)).const_add p
  have hfD : HasFDerivAt (fun y : Fin 3 → ℝ => A + y 0) (projCLM 0) w :=
    ((projCLM 0).hasFDerivAt (x := w)).const_add A
  have hfD_inv : HasFDerivAt (fun y : Fin 3 → ℝ => (A + y 0)⁻¹)
      (-((A + w 0) ^ 2)⁻¹ • projCLM 0) w :=
    (hasDerivAt_inv hden).comp_hasFDerivAt w hfD
  have hmul := hfN.mul hfD_inv
  have hEq : (fun y : Fin 3 → ℝ => (p + y 2) / (A + y 0)) =
      fun y : Fin 3 → ℝ => (p + y 2) * (A + y 0)⁻¹ := by
    ext y; exact div_eq_mul_inv _ _
  rw [hEq]
  refine hmul.congr_fderiv ?_
  ext h
  simp [rowCLM_apply, Fin.sum_univ_three, smul_eq_mul]
  field_simp [hden]

theorem hasFDerivAt_case67_euc_iterate {p A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (m : ℕ) {z : Fin 3 → ℝ} (hz : ∀ i, 0 < z i) :
    ∀ i : Fin 3, HasFDerivAt
      (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m] y) i)
      (rowCLM (case67EucJacMat p A m z i)) z := by
  induction m with
  | zero =>
    intro i
    refine ((projCLM i).hasFDerivAt (x := z)).congr_fderiv ?_
    ext h
    simp [case67EucJacMat, rowCLM_apply]
  | succ m ih =>
    intro i
    let Dm := case67EucJacMat p A m z
    have hDm_pi : HasFDerivAt ((case67StateMap p A)^[m])
        (ContinuousLinearMap.pi fun k => rowCLM (Dm k)) z :=
      hasFDerivAt_pi.mpr ih
    fin_cases i
    · change HasFDerivAt (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 0)
        (rowCLM (case67EucJacMat p A (m + 1) z 0)) z
      have hEq : (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 0) =
          fun y => ((case67StateMap p A)^[m] y) 1 := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      simpa [case67EucJacMat, Dm] using ih 1
    · change HasFDerivAt (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 1)
        (rowCLM (case67EucJacMat p A (m + 1) z 1)) z
      have hEq : (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 1) =
          fun y => ((case67StateMap p A)^[m] y) 2 := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      simpa [case67EucJacMat, Dm] using ih 2
    · have hEq : (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 2) =
          (fun w : Fin 3 → ℝ => (p + w 2) / (A + w 0)) ∘ (case67StateMap p A)^[m] := by
        ext y; rw [Function.comp_apply, Function.iterate_succ_apply']; rfl
      change HasFDerivAt (fun y : Fin 3 → ℝ => ((case67StateMap p A)^[m + 1] y) 2)
        (rowCLM (case67EucJacMat p A (m + 1) z 2)) z
      rw [hEq]
      let zm := (case67StateMap p A)^[m] z
      have hzm_pos : ∀ k, 0 < zm k :=
        iterate_pos_octant (case67StateMap_pos hp hA) m z hz
      have hstep := hasFDerivAt_case67_step (p := p) hA hzm_pos
      refine (hstep.comp z hDm_pi).congr_fderiv ?_
      ext h
      simp [case67EucJacMat, Dm, zm, rowCLM_apply, Fin.sum_univ_three]
      ring

/-- Exact bottom row `[-z_0 / (A + z_0), 0, z_2 / (p + z_2)]` of `D T_log`. -/
def case67LogJacRow (p A : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(z 0 / (A + z 0)), 0, z 2 / (p + z 2)]

/-- Exact `m`-step log-Jacobian matrix `D(T^[m])_log(u)` evaluated along `z = exp u`. -/
def case67LogJacMat (p A : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ
  | 0, _ => fun i j => if i = j then 1 else 0
  | m + 1, z =>
      let zm := (case67StateMap p A)^[m] z
      let r := case67LogJacRow p A zm
      let J := case67LogJacMat p A m z
      ![J 1, J 2, fun c => r 0 * J 0 c + r 2 * J 2 c]

theorem hasFDerivAt_case67_log_iterate {p A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (m : ℕ) (u : Fin 3 → ℝ) :
    let z0 : Fin 3 → ℝ := fun k => Real.exp (u k)
    let J := case67LogJacMat p A m z0
    ∀ i : Fin 3, HasFDerivAt
      (fun y : Fin 3 → ℝ => Real.log (((case67StateMap p A)^[m] (fun k => Real.exp (y k))) i))
      (rowCLM (J i)) u := by
  intro z0
  induction m with
  | zero =>
    intro J i
    have hEq : (fun y : Fin 3 → ℝ =>
        Real.log (((case67StateMap p A)^[0] (fun k => Real.exp (y k))) i)) =
        fun y : Fin 3 → ℝ => y i := by
      ext y; simp [Real.log_exp]
    rw [hEq]
    refine ((projCLM i).hasFDerivAt (x := u)).congr_fderiv ?_
    ext h
    simp [J, case67LogJacMat, rowCLM_apply]
  | succ m ih =>
    intro J i
    let Gm : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y k =>
      Real.log (((case67StateMap p A)^[m] (fun r => Real.exp (y r))) k)
    let Jm := case67LogJacMat p A m z0
    have hGm_pi : HasFDerivAt Gm (ContinuousLinearMap.pi fun k => rowCLM (Jm k)) u :=
      hasFDerivAt_pi.mpr ih
    have hGm_eq_exp : ∀ y : Fin 3 → ℝ,
        (fun k => Real.exp (Gm y k)) = (case67StateMap p A)^[m] (fun r => Real.exp (y r)) := by
      intro y; ext k
      exact Real.exp_log (iterate_pos_octant (case67StateMap_pos hp hA) m _
        (fun r => Real.exp_pos (y r)) k)
    fin_cases i
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 0))
        (rowCLM (J 0)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 0)) =
          fun y => Gm y 1 := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      simpa [J, case67LogJacMat, Jm] using ih 1
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 1))
        (rowCLM (J 1)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 1)) =
          fun y => Gm y 2 := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      simpa [J, case67LogJacMat, Jm] using ih 2
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 2))
        (rowCLM (J 2)) u
      let T2_log : (Fin 3 → ℝ) → ℝ := fun w =>
        Real.log ((p + 0 * Real.exp (w 0) + 0 * Real.exp (w 1) + 1 * Real.exp (w 2)) /
          (A + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + 0 * Real.exp (w 2)))
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case67StateMap p A)^[m + 1] (fun k => Real.exp (y k))) 2)) =
          T2_log ∘ Gm := by
        ext y
        rw [Function.comp_apply, Function.iterate_succ_apply', ← hGm_eq_exp y]
        dsimp [case67StateMap, T2_log]
        congr 2 <;> ring
      rw [hEq]
      let wm := Gm u
      have hwm_exp : (fun k => Real.exp (wm k)) = (case67StateMap p A)^[m] z0 := hGm_eq_exp u
      have hN_pos : 0 < p + 0 * Real.exp (wm 0) + 0 * Real.exp (wm 1) + 1 * Real.exp (wm 2) := by
        positivity
      have hD_pos : 0 < A + 1 * Real.exp (wm 0) + 0 * Real.exp (wm 1) + 0 * Real.exp (wm 2) := by
        positivity
      have hdN := (hasFDerivAt_affine_exp p ![0, 0, 1] wm).log hN_pos.ne'
      have hdD := (hasFDerivAt_affine_exp A ![1, 0, 0] wm).log hD_pos.ne'
      have hT2_eq : T2_log = fun w =>
          Real.log (p + 0 * Real.exp (w 0) + 0 * Real.exp (w 1) + 1 * Real.exp (w 2)) -
          Real.log (A + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + 0 * Real.exp (w 2)) := by
        ext w
        exact Real.log_div (by positivity) (by positivity)
      have hdT2 : HasFDerivAt T2_log
          (rowCLM (case67LogJacRow p A ((case67StateMap p A)^[m] z0))) wm := by
        rw [hT2_eq]
        refine (hdN.sub hdD).congr_fderiv ?_
        ext h
        have hw0 : Real.exp (wm 0) = ((case67StateMap p A)^[m] z0) 0 := congrFun hwm_exp 0
        have hw2 : Real.exp (wm 2) = ((case67StateMap p A)^[m] z0) 2 := congrFun hwm_exp 2
        simp [rowCLM_apply, Fin.sum_univ_three, case67LogJacRow, hw0, hw2, div_eq_inv_mul]
        ring
      refine (hdT2.comp u hGm_pi).congr_fderiv ?_
      ext h
      simp [J, case67LogJacMat, Jm, case67LogJacRow, rowCLM_apply, Fin.sum_univ_three]
      ring

theorem fderiv_case67_log_iterate_single {p A : ℝ}
    (hp : 0 < p) (hA : 0 < A) (m : ℕ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    (fderiv ℝ
      (fun y : Fin 3 → ℝ => Real.log (((case67StateMap p A)^[m] (fun k => Real.exp (y k))) i)) u)
      (Pi.single j 1) =
    case67LogJacMat p A m (fun k => Real.exp (u k)) i j := by
  rw [(hasFDerivAt_case67_log_iterate hp hA m u i).fderiv, rowCLM_single]

/-! ## 3. 1D `ψ` Scalar Tightening & Outward Integer-Scaled (`S = 10^6`) Mean-Value / Log-Jac Certifier -/

def psiQ (p A x : ℚ) : ℚ :=
  let u := A + x
  (p * u ^ 2 + (p + 1) * u + (p - A)) / u ^ 3

theorem psiQ_cast (p A x : ℚ) :
    (psiQ p A x : ℝ) = case67Psi (p : ℝ) (A : ℝ) (x : ℝ) := by
  unfold psiQ case67Psi
  push_cast
  rfl

def checkPsiStep (p A l s l' s' : ℚ) : Bool :=
  decide (0 ≤ l ∧ l ≤ l' ∧ l' < s' ∧ s' ≤ s) &&
  decide (l = l' ∨ l' ≤ psiQ p A s) &&
  decide (s' = s ∨ psiQ p A l ≤ s')

theorem psi_step_sound {p A l s l' s' : ℚ}
    (hp : 0 < p) (hA : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p)
    (hchk : checkPsiStep p A l s l' s' = true)
    {x : ℕ → ℝ} (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 3) = ((p : ℝ) + x (n + 2)) / ((A : ℝ) + x n))
    {N : ℕ} (hbox : ∀ n ≥ N, (l : ℝ) ≤ x n ∧ x n ≤ (s : ℝ)) :
    ∀ n ≥ N + 5, (l' : ℝ) ≤ x n ∧ x n ≤ (s' : ℝ) := by
  unfold checkPsiStep at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hord_d, hlo_d⟩, hhi_d⟩
  obtain ⟨hl0, hll', hl's', hs's⟩ := of_decide_eq_true hord_d
  have hlo := of_decide_eq_true hlo_d
  have hhi := of_decide_eq_true hhi_d
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hp_loR : (A : ℝ) / ((A : ℝ) ^ 2 + (A : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have hl0R : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
  have hs0R : (0 : ℝ) ≤ (s : ℝ) := le_trans hl0R (by exact_mod_cast (le_trans hll' (lt_of_lt_of_le hl's' hs's).le))
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have hsub := case67_two_step_subst hAR hx_nn hrec k
  change x (k + 5) = case67SubstMap (p : ℝ) (A : ℝ) (x k) (x (k + 1)) (x (k + 2)) at hsub
  obtain ⟨b0l, b0u⟩ := hbox k (by omega)
  obtain ⟨b1l, b1u⟩ := hbox (k + 1) (by omega)
  obtain ⟨b2l, b2u⟩ := hbox (k + 2) (by omega)
  have hge_psi : case67Psi (p : ℝ) (A : ℝ) (s : ℝ) ≤ x (k + 5) := by
    rw [hsub, ← case67SubstMap_diag hAR hs0R]
    exact case67SubstMap_antitone_all hpR hAR hp_loR
      (hx_nn k) (hx_nn (k + 1)) (hx_nn (k + 2)) b0u b1u b2u
  have hle_psi : x (k + 5) ≤ case67Psi (p : ℝ) (A : ℝ) (l : ℝ) := by
    rw [hsub, ← case67SubstMap_diag hAR hl0R]
    exact case67SubstMap_antitone_all hpR hAR hp_loR hl0R hl0R hl0R b0l b1l b2l
  constructor
  · rcases hlo with rfl | hleQ
    · exact (hbox (k + 5) (by omega)).1
    · have hleR : (l' : ℝ) ≤ case67Psi (p : ℝ) (A : ℝ) (s : ℝ) := by
        rw [← psiQ_cast]; exact_mod_cast hleQ
      exact le_trans hleR hge_psi
  · rcases hhi with rfl | hleQ
    · exact (hbox (k + 5) (by omega)).2
    · have hleR : case67Psi (p : ℝ) (A : ℝ) (l : ℝ) ≤ (s' : ℝ) := by
        rw [← psiQ_cast]; exact_mod_cast hleQ
      exact le_trans hle_psi hleR

def checkPsiChain (p A : ℚ) : List (ℚ × ℚ) → Bool
  | [] => false
  | [_] => true
  | (l, s) :: (l', s') :: rest =>
      checkPsiStep p A l s l' s' && checkPsiChain p A ((l', s') :: rest)

theorem psi_chain_sound {p A : ℚ}
    (hp : 0 < p) (hA : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) :
    ∀ (stages : List (ℚ × ℚ)) (l₀ s₀ l_f s_f : ℚ),
      stages.head? = some (l₀, s₀) →
      stages.getLast? = some (l_f, s_f) →
      checkPsiChain p A stages = true →
      ∀ {x : ℕ → ℝ}, (∀ n, 0 ≤ x n) →
      (∀ n, x (n + 3) = ((p : ℝ) + x (n + 2)) / ((A : ℝ) + x n)) →
      (∃ N, ∀ n ≥ N, (l₀ : ℝ) ≤ x n ∧ x n ≤ (s₀ : ℝ)) →
      ∃ N', ∀ n ≥ N', (l_f : ℝ) ≤ x n ∧ x n ≤ (s_f : ℝ)
  | [], _, _, _, _, hhead, _, _, _, _, _, _ => by simp at hhead
  | [(l, s)], l₀, s₀, l_f, s_f, hhead, hlast, _, _, _, _, hbox => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      rcases hhead with ⟨rfl, rfl⟩
      rcases hlast with ⟨rfl, rfl⟩
      exact hbox
  | (l, s) :: (l', s') :: rest, l₀, s₀, l_f, s_f, hhead, hlast, hchk, x, hx_nn, hrec, ⟨N, hN⟩ => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      simp only [checkPsiChain, Bool.and_eq_true] at hchk
      have hnext := psi_step_sound hp hA hp_lo hchk.1 hx_nn hrec hN
      have hlast' : ((l', s') :: rest).getLast? = some (l_f, s_f) := by simpa using hlast
      exact psi_chain_sound hp hA hp_lo ((l', s') :: rest) l' s' l_f s_f
        rfl hlast' hchk.2 hx_nn hrec ⟨N + 5, hnext⟩

/-! ### Outward Integer-Scaled (`S = 10^6`) Interval Operations -/

abbrev Iv := ℤ × ℤ

def ivScale : ℤ := 1000000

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
def ivInter (I J : Iv) : Iv := (max I.1 J.1, min I.2 J.2)
def ivAbsHi (I : Iv) : ℤ := max (-I.1) I.2

def ivMul (I J : Iv) : Iv :=
  let p1 := I.1 * J.1
  let p2 := I.1 * J.2
  let p3 := I.2 * J.1
  let p4 := I.2 * J.2
  (min (min p1 p2) (min p3 p4) / ivScale,
    cdivZ (max (max p1 p2) (max p3 p4)) ivScale)

def ivRatioSelf (xI AI : Iv) : Iv :=
  ((ivScale * xI.1) / (AI.2 + xI.1), cdivZ (ivScale * xI.2) (AI.1 + xI.2))

def ivDivPos (numI denI : Iv) : Iv :=
  ((ivScale * numI.1) / denI.2, cdivZ (ivScale * numI.2) denI.1)

theorem inIv_add {I J : Iv} {x y : ℝ} (hx : inIv I x) (hy : inIv J y) :
    inIv (ivAdd I J) (x + y) := by
  unfold inIv ivAdd at *; push_cast; constructor <;> linarith

theorem inIv_neg {I : Iv} {x : ℝ} (hx : inIv I x) :
    inIv (ivNeg I) (-x) := by
  unfold inIv ivNeg at *; push_cast; constructor <;> linarith

theorem inIv_inter {I J : Iv} {x : ℝ} (hI : inIv I x) (hJ : inIv J x) :
    inIv (ivInter I J) x := by
  unfold inIv ivInter at *; push_cast
  exact ⟨max_le hI.1 hJ.1, le_min hI.2 hJ.2⟩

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
  exact ⟨le_trans (min_le_min (hlinY a₁).1 (hlinY a₂).1) hlinX.1,
    le_trans hlinX.2 (max_le_max (hlinY a₁).2 (hlinY a₂).2)⟩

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
  have hxI_le : xI.1 ≤ xI.2 := by exact_mod_cast (hx.1.trans hx.2)
  have hAI_le : AI.1 ≤ AI.2 := by exact_mod_cast (hA.1.trans hA.2)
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

theorem inIv_divPos {numI denI : Iv} {num den : ℝ}
    (hnum0 : 0 ≤ numI.1) (hden0 : 0 < denI.1)
    (hnum : inIv numI num) (hden : inIv denI den) :
    inIv (ivDivPos numI denI) (num / den) := by
  unfold inIv ivDivPos at *
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  have hden_le : denI.1 ≤ denI.2 := by exact_mod_cast (hden.1.trans hden.2)
  have hd2_pos : 0 < denI.2 := lt_of_lt_of_le hden0 hden_le
  have hdenR_pos : 0 < den := by
    have h1 : (0 : ℝ) < (denI.1 : ℝ) := by exact_mod_cast hden0
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 hden.1) hS.le
  have hnumR0 : (0 : ℝ) ≤ (numI.1 : ℝ) := by exact_mod_cast hnum0
  have hdenR0 : (0 : ℝ) < (denI.1 : ℝ) := by exact_mod_cast hden0
  constructor
  · have h1 := mul_ediv_le_int (ivScale * numI.1) hd2_pos
    have hd2R : (0 : ℝ) < (denI.2 : ℝ) := by exact_mod_cast hd2_pos
    have h2 : (denI.2 : ℝ) * ((((ivScale * numI.1) / denI.2 : ℤ) : ℝ) * den) ≤
        (denI.2 : ℝ) * ((ivScale : ℝ) * num) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hdenR_pos.le
      have hcross : ((ivScale * numI.1 : ℤ) : ℝ) * den ≤
          (denI.2 : ℝ) * ((ivScale : ℝ) * num) := by
        push_cast
        have h1' : (numI.1 : ℝ) * ((ivScale : ℝ) * den) ≤ (numI.1 : ℝ) * (denI.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hden.2 hnumR0
        have h2' : (numI.1 : ℝ) * (denI.2 : ℝ) ≤ ((ivScale : ℝ) * num) * (denI.2 : ℝ) :=
          mul_le_mul_of_nonneg_right hnum.1 hd2R.le
        linarith
      linarith
    have h3 := le_of_mul_le_mul_left h2 hd2R
    dsimp only
    rw [← mul_div_assoc, le_div_iff₀ hdenR_pos]
    exact h3
  · have h1 := le_mul_cdivZ (ivScale * numI.2) hden0
    have h2 : (denI.1 : ℝ) * ((ivScale : ℝ) * num) ≤
        (denI.1 : ℝ) * ((cdivZ (ivScale * numI.2) denI.1 : ℝ) * den) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hdenR_pos.le
      have hcross : (denI.1 : ℝ) * ((ivScale : ℝ) * num) ≤
          ((ivScale * numI.2 : ℤ) : ℝ) * den := by
        push_cast
        have hnum_nn : 0 ≤ num := by nlinarith [hnum.1]
        have hnum2_nn : (0 : ℝ) ≤ (numI.2 : ℝ) := le_trans hnumR0 (hnum.1.trans hnum.2)
        have h1' : (denI.1 : ℝ) * ((ivScale : ℝ) * num) ≤ (denI.1 : ℝ) * (numI.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hnum.2 hdenR0.le
        have h2' : (denI.1 : ℝ) * (numI.2 : ℝ) ≤ ((ivScale : ℝ) * den) * (numI.2 : ℝ) :=
          mul_le_mul_of_nonneg_right hden.1 hnum2_nn
        linarith
      linarith
    have h3 := le_of_mul_le_mul_left h2 hdenR0
    dsimp only
    rw [← mul_div_assoc, div_le_iff₀ hdenR_pos]
    exact h3

def ratToIv (q : ℚ) : Iv :=
  ((ivScale * q.num) / q.den, cdivZ (ivScale * q.num) q.den)

theorem inIv_ratToIv (q : ℚ) : inIv (ratToIv q) (q : ℝ) := by
  unfold inIv ratToIv
  dsimp only
  have hden_pos : (0 : ℤ) < q.den := Nat.cast_pos.mpr q.pos
  have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have h1 := mul_ediv_le_int (ivScale * q.num) hden_pos
  have h2 := le_mul_cdivZ (ivScale * q.num) hden_pos
  rw [Rat.cast_def q, ← mul_div_assoc]
  exact ⟨(le_div_iff₀' hdenR).mpr (by exact_mod_cast h1),
    (div_le_iff₀' hdenR).mpr (by exact_mod_cast h2)⟩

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
    dsimp [pt]; rw [mul_div_cancel_left₀ _ hG_pos.ne']; linarith
  obtain ⟨k_nat, hk_lt, hpt_lo, hpt_hi⟩ := hcover G hG hXG
  refine ⟨⟨k_nat, hk_lt⟩, ?_, ?_⟩
  · dsimp [gridSubIv]; push_cast
    have hed := mul_ediv_le_int ((k_nat : ℤ) * (UN - LN)) hG_int
    have hdiv : (((k_nat : ℤ) * (UN - LN) / (G : ℤ) : ℤ) : ℝ) ≤
        (k_nat : ℝ) * ((UN : ℝ) - (LN : ℝ)) / (G : ℝ) := by
      rw [le_div_iff₀' hG_pos]; exact_mod_cast hed
    dsimp [pt] at hpt_lo; linarith
  · dsimp [gridSubIv]; push_cast
    have hcd := le_mul_cdivZ (((k_nat : ℤ) + 1) * (UN - LN)) hG_int
    have hdiv : ((k_nat : ℝ) + 1) * ((UN : ℝ) - (LN : ℝ)) / (G : ℝ) ≤
        (cdivZ (((k_nat : ℤ) + 1) * (UN - LN)) (G : ℤ) : ℝ) := by
      rw [div_le_iff₀' hG_pos]; exact_mod_cast hcd
    dsimp [pt] at hpt_hi; push_cast at hpt_hi; linarith

/-! ### Mean-Value Euclidean Propagator (`iv67EucMVIter`) & Plain Log-Jacobian Propagator -/

abbrev EucMVState := (Fin 3 → Iv) × (Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)

def iv67EucMVStep (pI AI : Iv) (rads : Fin 3 → ℤ) (st : EucMVState) : Option EucMVState :=
  let zI := st.1
  let zMid := st.2.1
  let DI := st.2.2
  let uI := zI 0; let vI := zI 1; let wI := zI 2
  let numI := ivAdd pI wI
  let denI := ivAdd AI uI
  let denSqI := ivMul denI denI
  let numMid := ivAdd pI (zMid 2)
  let denMid := ivAdd AI (zMid 0)
  if 0 ≤ numI.1 ∧ 0 < denI.1 ∧ 0 < denSqI.1 ∧ 0 ≤ numMid.1 ∧ 0 < denMid.1 then
    let nxt_naive := ivDivPos numI denI
    let nxtMid := ivDivPos numMid denMid
    let d0 := ivNeg (ivDivPos numI denSqI)
    let d2 := ivDivPos (ivScale, ivScale) denI
    let nrowD : Fin 3 → Iv := fun c => ivAdd (ivMul d0 (DI 0 c)) (ivMul d2 (DI 2 c))
    let err := cdivZ (ivAbsHi (nrowD 0) * rads 0 + ivAbsHi (nrowD 1) * rads 1 +
      ivAbsHi (nrowD 2) * rads 2) ivScale
    let nxt_mv : Iv := (nxtMid.1 - err, nxtMid.2 + err)
    let nxtZ := ivInter nxt_naive nxt_mv
    some (![vI, wI, nxtZ], ![zMid 1, zMid 2, nxtMid], ![DI 1, DI 2, nrowD])
  else
    none

def iv67EucMVIterLoop (pI AI : Iv) (rads : Fin 3 → ℤ) :
    ℕ → EucMVState → Option EucMVState
  | 0, st => some st
  | m + 1, st =>
      match iv67EucMVIterLoop pI AI rads m st with
      | none => none
      | some st' => iv67EucMVStep pI AI rads st'

def iv67EucMVIter (pI AI : Iv) (m : ℕ) (cI : Fin 3 → Iv) : Option (Fin 3 → Iv) :=
  if (∀ r : Fin 3, 0 < (cI r).1 ∧ (cI r).1 ≤ (cI r).2) then
    let mids : Fin 3 → ℤ := fun r => ((cI r).1 + (cI r).2) / 2
    let rads : Fin 3 → ℤ := fun r => max (mids r - (cI r).1) ((cI r).2 - mids r)
    let zMid₀ : Fin 3 → Iv := fun r => (mids r, mids r)
    let idD : Fin 3 → Fin 3 → Iv := fun r c => if r = c then (ivScale, ivScale) else (0, 0)
    match iv67EucMVIterLoop pI AI rads m (cI, zMid₀, idD) with
    | none => none
    | some (zOut, _, _) => some zOut
  else
    none

theorem iv67EucMVIter_sound {pI AI : Iv} {p A : ℝ}
    (hp_pos : 0 < p) (hA_pos : 0 < A)
    (hp : inIv pI p) (hA : inIv AI A)
    (m : ℕ) (cI zOut : Fin 3 → Iv)
    (hiter : iv67EucMVIter pI AI m cI = some zOut)
    {z₀ : Fin 3 → ℝ} (hz₀ : ∀ r, inIv (cI r) (z₀ r)) :
    ∀ i : Fin 3, inIv (zOut i) (((case67StateMap p A)^[m] z₀) i) := by
  unfold iv67EucMVIter at hiter
  split_ifs at hiter with hc_guard
  let mids : Fin 3 → ℤ := fun r => ((cI r).1 + (cI r).2) / 2
  let rads : Fin 3 → ℤ := fun r => max (mids r - (cI r).1) ((cI r).2 - mids r)
  let zMid₀ : Fin 3 → Iv := fun r => (mids r, mids r)
  let idD : Fin 3 → Fin 3 → Iv := fun r c => if r = c then (ivScale, ivScale) else (0, 0)
  have hS_int : (0 : ℤ) < ivScale := by decide
  have hS : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast hS_int
  let mid : Fin 3 → ℝ := fun r => (mids r : ℝ) / (ivScale : ℝ)
  have hmid_cI : ∀ r : Fin 3, inIv (cI r) (mid r) := by
    intro r
    obtain ⟨_, hle⟩ := hc_guard r
    have hm1 : (cI r).1 ≤ mids r := by dsimp [mids]; omega
    have hm2 : mids r ≤ (cI r).2 := by dsimp [mids]; omega
    unfold inIv
    have hmul : (ivScale : ℝ) * mid r = (mids r : ℝ) := mul_div_cancel₀ _ hS.ne'
    rw [hmul]
    exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  have hmid_zMid₀ : ∀ r : Fin 3, inIv (zMid₀ r) (mid r) := by
    intro r; unfold inIv; dsimp [zMid₀, mid]
    rw [mul_div_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hz_rad : ∀ z : Fin 3 → ℝ, (∀ r, inIv (cI r) (z r)) →
      ∀ r, (ivScale : ℝ) * |z r - mid r| ≤ (rads r : ℝ) := by
    intro z hz r
    have hmul : (ivScale : ℝ) * (z r - mid r) = (ivScale : ℝ) * z r - (mids r : ℝ) := by
      dsimp [mid]; field_simp [hS.ne']
    rw [← abs_of_pos hS, ← abs_mul, hmul]
    obtain ⟨hz1, hz2⟩ := hz r
    have hr1 : ((mids r - (cI r).1 : ℤ) : ℝ) ≤ (rads r : ℝ) := by
      dsimp [rads]; exact_mod_cast le_max_left _ _
    have hr2 : (((cI r).2 - mids r : ℤ) : ℝ) ≤ (rads r : ℝ) := by
      dsimp [rads]; exact_mod_cast le_max_right _ _
    push_cast at hr1 hr2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcell_pos : ∀ z : Fin 3 → ℝ, (∀ r, inIv (cI r) (z r)) → ∀ r, 0 < z r := by
    intro z hz r
    have h1 : (0 : ℝ) < ((cI r).1 : ℝ) := by exact_mod_cast (hc_guard r).1
    exact pos_of_mul_pos_right (lt_of_lt_of_le h1 (hz r).1) hS.le
  -- Simultaneous induction on `s` over all `z` in `cI`
  have hloop : ∀ (s : ℕ) (st : EucMVState),
      iv67EucMVIterLoop pI AI rads s (cI, zMid₀, idD) = some st →
      (∀ i, inIv (st.2.1 i) (((case67StateMap p A)^[s] mid) i)) ∧
      (∀ z : Fin 3 → ℝ, (∀ r, inIv (cI r) (z r)) →
        (∀ i, inIv (st.1 i) (((case67StateMap p A)^[s] z) i)) ∧
        (∀ i c, inIv (st.2.2 i c) (case67EucJacMat p A s z i c))) := by
    intro s
    induction s with
    | zero =>
      intro st hst
      simp only [iv67EucMVIterLoop, Option.some.injEq] at hst
      subst hst
      refine ⟨hmid_zMid₀, fun z hz => ⟨hz, fun i c => ?_⟩⟩
      by_cases hic : i = c <;> simp [hic, idD, case67EucJacMat, inIv]
    | succ s ih =>
      intro st hst
      simp only [iv67EucMVIterLoop] at hst
      cases hs_eq : iv67EucMVIterLoop pI AI rads s (cI, zMid₀, idD) with
      | none => rw [hs_eq] at hst; simp at hst
      | some st_s =>
        rw [hs_eq] at hst
        obtain ⟨hmid_s, hall_s⟩ := ih st_s hs_eq
        dsimp only [iv67EucMVStep] at hst
        split_ifs at hst with hg
        simp only [Option.some.injEq] at hst
        subst hst
        rcases hg with ⟨hnum0, hden0, hdenSq0, hnumM0, hdenM0⟩
        -- First prove `nxtMid` encloses `((T^[s+1] mid) 2)`
        have hnxtMid : inIv (ivDivPos (ivAdd pI (st_s.2.1 2)) (ivAdd AI (st_s.2.1 0)))
            (((case67StateMap p A)^[s + 1] mid) 2) := by
          rw [Function.iterate_succ_apply']
          dsimp [case67StateMap]
          exact inIv_divPos hnumM0 hdenM0 (inIv_add hp (hmid_s 2)) (inIv_add hA (hmid_s 0))
        have hmid_next : ∀ i, inIv (![st_s.2.1 1, st_s.2.1 2,
            ivDivPos (ivAdd pI (st_s.2.1 2)) (ivAdd AI (st_s.2.1 0))] i)
            (((case67StateMap p A)^[s + 1] mid) i) := by
          intro i
          fin_cases i
          · rw [Function.iterate_succ_apply']; exact hmid_s 1
          · rw [Function.iterate_succ_apply']; exact hmid_s 2
          · exact hnxtMid
        -- Helper: for ANY `y` in `cI`, `nrowD` encloses `case67EucJacMat p A (s + 1) y 2`
        let denI := ivAdd AI (st_s.1 0)
        let numI := ivAdd pI (st_s.1 2)
        let denSqI := ivMul denI denI
        let d0 := ivNeg (ivDivPos numI denSqI)
        let d2 := ivDivPos (ivScale, ivScale) denI
        let nrowD : Fin 3 → Iv := fun c => ivAdd (ivMul d0 (st_s.2.2 0 c)) (ivMul d2 (st_s.2.2 2 c))
        have hnrowD_all : ∀ y : Fin 3 → ℝ, (∀ r, inIv (cI r) (y r)) →
            ∀ c : Fin 3, inIv (nrowD c) (case67EucJacMat p A (s + 1) y 2 c) := by
          intro y hy c
          obtain ⟨hy_z, hy_D⟩ := hall_s y hy
          let ym := (case67StateMap p A)^[s] y
          have hnum_y : inIv numI (p + ym 2) := inIv_add hp (hy_z 2)
          have hden_y : inIv denI (A + ym 0) := inIv_add hA (hy_z 0)
          have hdenSq_y : inIv denSqI ((A + ym 0) ^ 2) := by
            simpa [sq] using inIv_mul hden_y hden_y
          have hd0_y : inIv d0 (-((p + ym 2) / (A + ym 0) ^ 2)) :=
            inIv_neg (inIv_divPos hnum0 hdenSq0 hnum_y hdenSq_y)
          have hone : inIv (ivScale, ivScale) (1 : ℝ) := by unfold inIv; simp
          have hd2_y : inIv d2 (1 / (A + ym 0)) :=
            inIv_divPos hS_int.le hden0 hone hden_y
          dsimp [case67EucJacMat, nrowD, ym]
          exact inIv_add (inIv_mul hd0_y (hy_D 0 c)) (inIv_mul hd2_y (hy_D 2 c))
        refine ⟨hmid_next, fun z hz => ?_⟩
        obtain ⟨hz_s, hD_s⟩ := hall_s z hz
        -- 1. Naive bound at `z`
        have hnaive : inIv (ivDivPos numI denI) (((case67StateMap p A)^[s + 1] z) 2) := by
          rw [Function.iterate_succ_apply']
          dsimp [case67StateMap]
          exact inIv_divPos hnum0 hden0 (inIv_add hp (hz_s 2)) (inIv_add hA (hz_s 0))
        -- 2. Mean-Value bound along `ξ t = mid + t • (z - mid)` for `t ∈ [0, 1]`
        let ξ : ℝ → Fin 3 → ℝ := fun t r => mid r + t * (z r - mid r)
        have hξ_cI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin 3, inIv (cI r) (ξ t r) := by
          intro t ⟨ht0, ht1⟩ r
          obtain ⟨m1, m2⟩ := hmid_cI r
          obtain ⟨z1, z2⟩ := hz r
          unfold inIv; dsimp [ξ]
          constructor <;> nlinarith
        have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ (z - mid) t := by
          intro t
          rw [hasDerivAt_pi]
          intro r
          dsimp [ξ]
          rw [hasDerivAt_const_add_iff]
          simpa using (hasDerivAt_id t).mul_const (z r - mid r)
        let φ : ℝ → ℝ := fun t => ((case67StateMap p A)^[s + 1] (ξ t)) 2
        have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt φ ((rowCLM (case67EucJacMat p A (s + 1) (ξ t) 2)) (z - mid)) t := by
          intro t ht
          have hpos_ξ := hcell_pos (ξ t) (hξ_cI t ht)
          exact (hasFDerivAt_case67_euc_iterate hp_pos hA_pos (s + 1) hpos_ξ 2).comp_hasDerivAt t
            (hξ_deriv t)
        have hφ_cont : ContinuousOn φ (Icc 0 1) :=
          fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨ct, hct_mem, hct_eq⟩ := exists_hasDerivAt_eq_slope φ
          (fun t => (rowCLM (case67EucJacMat p A (s + 1) (ξ t) 2)) (z - mid))
          (by norm_num : (0 : ℝ) < 1) hφ_cont
          (fun t ht => hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
        have hξ1 : ξ 1 = z := by ext r; dsimp [ξ]; ring
        have hξ0 : ξ 0 = mid := by ext r; dsimp [ξ]; ring
        change (rowCLM (case67EucJacMat p A (s + 1) (ξ ct) 2)) (z - mid) =
          (((case67StateMap p A)^[s + 1] (ξ 1)) 2 - ((case67StateMap p A)^[s + 1] (ξ 0)) 2) / (1 - 0) at hct_eq
        rw [hξ1, hξ0, sub_zero, div_one, rowCLM_apply, Fin.sum_univ_three] at hct_eq
        have hct_Icc : ct ∈ Icc (0 : ℝ) 1 := ⟨hct_mem.1.le, hct_mem.2.le⟩
        have hJ_ct := hnrowD_all (ξ ct) (hξ_cI ct hct_Icc)
        let err := cdivZ (ivAbsHi (nrowD 0) * rads 0 + ivAbsHi (nrowD 1) * rads 1 +
          ivAbsHi (nrowD 2) * rads 2) ivScale
        have herr_bound : (ivScale : ℝ) *
            |((case67StateMap p A)^[s + 1] z) 2 - ((case67StateMap p A)^[s + 1] mid) 2| ≤
            (err : ℝ) := by
          let row := case67EucJacMat p A (s + 1) (ξ ct) 2
          have hct_eq' : ((case67StateMap p A)^[s + 1] z) 2 -
              ((case67StateMap p A)^[s + 1] mid) 2 =
              row 0 * (z 0 - mid 0) + row 1 * (z 1 - mid 1) + row 2 * (z 2 - mid 2) := by
            dsimp [row]; simpa [Pi.sub_apply] using hct_eq.symm
          have habs_diff : |((case67StateMap p A)^[s + 1] z) 2 -
              ((case67StateMap p A)^[s + 1] mid) 2| ≤
              |row 0| * |z 0 - mid 0| + |row 1| * |z 1 - mid 1| + |row 2| * |z 2 - mid 2| := by
            rw [hct_eq']
            have t1 := abs_add_le (row 0 * (z 0 - mid 0) + row 1 * (z 1 - mid 1))
              (row 2 * (z 2 - mid 2))
            have t2 := abs_add_le (row 0 * (z 0 - mid 0)) (row 1 * (z 1 - mid 1))
            simp only [abs_mul] at t1 t2
            linarith
          have j0 := inIv_abs_le (hJ_ct 0)
          have j1 := inIv_abs_le (hJ_ct 1)
          have j2 := inIv_abs_le (hJ_ct 2)
          have r0 := hz_rad z hz 0
          have r1 := hz_rad z hz 1
          have r2 := hz_rad z hz 2
          have m0 : ((ivScale : ℝ) * |row 0|) * ((ivScale : ℝ) * |z 0 - mid 0|) ≤
              (ivAbsHi (nrowD 0) : ℝ) * (rads 0 : ℝ) :=
            mul_le_mul j0 r0 (by positivity) (le_trans (by positivity) j0)
          have m1 : ((ivScale : ℝ) * |row 1|) * ((ivScale : ℝ) * |z 1 - mid 1|) ≤
              (ivAbsHi (nrowD 1) : ℝ) * (rads 1 : ℝ) :=
            mul_le_mul j1 r1 (by positivity) (le_trans (by positivity) j1)
          have m2 : ((ivScale : ℝ) * |row 2|) * ((ivScale : ℝ) * |z 2 - mid 2|) ≤
              (ivAbsHi (nrowD 2) : ℝ) * (rads 2 : ℝ) :=
            mul_le_mul j2 r2 (by positivity) (le_trans (by positivity) j2)
          have hS2 : (ivScale : ℝ) * ((ivScale : ℝ) *
              |((case67StateMap p A)^[s + 1] z) 2 - ((case67StateMap p A)^[s + 1] mid) 2|) ≤
              ((ivAbsHi (nrowD 0) * rads 0 + ivAbsHi (nrowD 1) * rads 1 +
                ivAbsHi (nrowD 2) * rads 2 : ℤ) : ℝ) := by
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left habs_diff (sq_nonneg (ivScale : ℝ))]
          have hcd := le_mul_cdivZ (ivAbsHi (nrowD 0) * rads 0 + ivAbsHi (nrowD 1) * rads 1 +
            ivAbsHi (nrowD 2) * rads 2) hS_int
          exact le_of_mul_le_mul_left (hS2.trans hcd) hS
        have hmv : inIv ((ivDivPos (ivAdd pI (st_s.2.1 2)) (ivAdd AI (st_s.2.1 0))).1 - err,
            (ivDivPos (ivAdd pI (st_s.2.1 2)) (ivAdd AI (st_s.2.1 0))).2 + err)
            (((case67StateMap p A)^[s + 1] z) 2) := by
          unfold inIv at hnxtMid ⊢
          push_cast
          have hsplit : (ivScale : ℝ) *
              (((case67StateMap p A)^[s + 1] z) 2 - ((case67StateMap p A)^[s + 1] mid) 2) =
              (ivScale : ℝ) * ((case67StateMap p A)^[s + 1] z) 2 -
              (ivScale : ℝ) * ((case67StateMap p A)^[s + 1] mid) 2 := by ring
          have habs_s : |(ivScale : ℝ) * ((case67StateMap p A)^[s + 1] z) 2 -
              (ivScale : ℝ) * ((case67StateMap p A)^[s + 1] mid) 2| ≤ (err : ℝ) := by
            rwa [← hsplit, abs_mul, abs_of_pos hS]
          obtain ⟨b1, b2⟩ := abs_le.mp habs_s
          exact ⟨by linarith [hnxtMid.1], by linarith [hnxtMid.2]⟩
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          · rw [Function.iterate_succ_apply']; exact hz_s 1
          · rw [Function.iterate_succ_apply']; exact hz_s 2
          · exact inIv_inter hnaive hmv
        · intro i c
          fin_cases i
          · exact hD_s 1 c
          · exact hD_s 2 c
          · exact hnrowD_all z hz c
  cases hloop_eq : iv67EucMVIterLoop pI AI rads m (cI, zMid₀, idD) with
  | none =>
    change (match iv67EucMVIterLoop pI AI rads m (cI, zMid₀, idD) with
      | none => none
      | some (zOut, _, _) => some zOut) = some zOut at hiter
    rw [hloop_eq] at hiter; simp at hiter
  | some st_f =>
    change (match iv67EucMVIterLoop pI AI rads m (cI, zMid₀, idD) with
      | none => none
      | some (zOut, _, _) => some zOut) = some zOut at hiter
    rw [hloop_eq] at hiter
    simp only [Option.some.injEq] at hiter
    subst hiter
    exact ((hloop m st_f hloop_eq).2 z₀ hz₀).1

/-! ### MV + `ψ` Box-Tightening Stage Checker -/

def checkMVBoxStep (p A : ℚ) (m : ℕ) (G : ℕ) (l s lm sm lp sp : ℚ) : Bool :=
  let pI := ratToIv p
  let AI := ratToIv A
  let LN := (ivScale * l.num) / (l.den : ℤ)
  let UN := cdivZ (ivScale * s.num) (s.den : ℤ)
  decide (0 < l ∧ l ≤ lm ∧ lm < sm ∧ sm ≤ s ∧ 1 ≤ G) &&
  ((List.finRange G).all fun i =>
    (List.finRange G).all fun j =>
      (List.finRange G).all fun k =>
        match iv67EucMVIter pI AI m
          ![gridSubIv LN UN G i, gridSubIv LN UN G j, gridSubIv LN UN G k] with
        | none => false
        | some zOut =>
            decide ((l = lm ∨ (lm : ℚ) ≤ ((zOut 2).1 : ℚ) / (ivScale : ℚ)) ∧
              (sm = s ∨ ((zOut 2).2 : ℚ) / (ivScale : ℚ) ≤ (sm : ℚ)))) &&
  checkPsiStep p A lm sm lp sp

theorem mv_box_step_sound {p A : ℚ} {m G : ℕ} {l s lm sm lp sp : ℚ}
    (hp : 0 < p) (hA : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p)
    (hchk : checkMVBoxStep p A m G l s lm sm lp sp = true)
    {x : ℕ → ℝ} (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 3) = ((p : ℝ) + x (n + 2)) / ((A : ℝ) + x n))
    {N : ℕ} (hbox : ∀ n ≥ N, (l : ℝ) ≤ x n ∧ x n ≤ (s : ℝ)) :
    ∀ n ≥ N + m + 7, (lp : ℝ) ≤ x n ∧ x n ≤ (sp : ℝ) := by
  unfold checkMVBoxStep at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
  rcases hchk with ⟨⟨hord_d, hcells⟩, hpsi⟩
  obtain ⟨hl_pos, hllm, hlmsm, hsms, hG⟩ := of_decide_eq_true hord_d
  have hls : l ≤ s := le_trans hllm (le_trans hlmsm.le hsms)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hS : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
  have hmid_box : ∀ n ≥ N + m + 2, (lm : ℝ) ≤ x n ∧ x n ≤ (sm : ℝ) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + m + 2 := ⟨n - m - 2, by omega⟩
    obtain ⟨b0l, b0u⟩ := hbox k (by omega)
    obtain ⟨b1l, b1u⟩ := hbox (k + 1) (by omega)
    obtain ⟨b2l, b2u⟩ := hbox (k + 2) (by omega)
    obtain ⟨i0, hi0⟩ := exists_gridSubIv_mem hls hG b0l b0u
    obtain ⟨j0, hj0⟩ := exists_gridSubIv_mem hls hG b1l b1u
    obtain ⟨k0, hk0⟩ := exists_gridSubIv_mem hls hG b2l b2u
    have hcell := hcells i0 j0 k0
    let LN := (ivScale * l.num) / (l.den : ℤ)
    let UN := cdivZ (ivScale * s.num) (s.den : ℤ)
    let cI : Fin 3 → Iv := ![gridSubIv LN UN G i0, gridSubIv LN UN G j0, gridSubIv LN UN G k0]
    cases hiter : iv67EucMVIter (ratToIv p) (ratToIv A) m cI with
    | none =>
      change (match iv67EucMVIter (ratToIv p) (ratToIv A) m cI with
        | none => false | some _ => _) = true at hcell
      rw [hiter] at hcell; simp at hcell
    | some zOut =>
      change (match iv67EucMVIter (ratToIv p) (ratToIv A) m cI with
        | none => false | some _ => _) = true at hcell
      rw [hiter] at hcell
      obtain ⟨hlo_c, hhi_c⟩ := of_decide_eq_true hcell
      let z₀ : Fin 3 → ℝ := ![x k, x (k + 1), x (k + 2)]
      have hz₀_mem : ∀ r : Fin 3, inIv (cI r) (z₀ r) := by
        intro r; fin_cases r
        · exact hi0
        · exact hj0
        · exact hk0
      have hzOut := iv67EucMVIter_sound hpR hAR (inIv_ratToIv p) (inIv_ratToIv A)
        m cI zOut hiter hz₀_mem 2
      let y : ℕ → ℝ := fun r => x (k + r)
      have hy_rec : ∀ r, y (r + 3) = ((p : ℝ) + y (r + 2)) / ((A : ℝ) + y r) := fun r => by
        dsimp [y]; rw [show k + (r + 3) = (k + r) + 3 by omega,
          show k + (r + 2) = (k + r) + 2 by omega]; exact hrec (k + r)
      have hiter_eq : ((case67StateMap (p : ℝ) (A : ℝ))^[m] z₀) 2 = x (k + m + 2) := by
        have h1 := congrFun (case67StateMap_orbit_iterate hy_rec m) 2
        simpa [z₀, y, Nat.add_assoc] using h1
      rw [hiter_eq] at hzOut
      unfold inIv at hzOut
      constructor
      · rcases hlo_c with rfl | hleQ
        · exact (hbox (k + m + 2) (by omega)).1
        · have hleR : (lm : ℝ) ≤ ((zOut 2).1 : ℝ) / (ivScale : ℝ) := by exact_mod_cast hleQ
          have hdiv : ((zOut 2).1 : ℝ) / (ivScale : ℝ) ≤ x (k + m + 2) :=
            (div_le_iff₀' hS).mpr hzOut.1
          exact le_trans hleR hdiv
      · rcases hhi_c with rfl | hleQ
        · exact (hbox (k + m + 2) (by omega)).2
        · have hleR : ((zOut 2).2 : ℝ) / (ivScale : ℝ) ≤ (sm : ℝ) := by exact_mod_cast hleQ
          have hdiv : x (k + m + 2) ≤ ((zOut 2).2 : ℝ) / (ivScale : ℝ) :=
            (le_div_iff₀' hS).mpr hzOut.2
          exact le_trans hdiv hleR
  intro n hn
  exact psi_step_sound hp hA hp_lo hpsi hx_nn hrec hmid_box n (by omega)

abbrev MVStage := ℕ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

def checkMVChain (p A : ℚ) (m : ℕ) : List MVStage → Bool
  | [] => false
  | [(G, l, s, lm, sm, lp, sp)] => checkMVBoxStep p A m G l s lm sm lp sp
  | (G, l, s, lm, sm, lp, sp) :: (G', l', s', lm', sm', lp', sp') :: rest =>
      decide (lp = l' ∧ sp = s') &&
      checkMVBoxStep p A m G l s lm sm lp sp &&
      checkMVChain p A m ((G', l', s', lm', sm', lp', sp') :: rest)

theorem mv_chain_sound {p A : ℚ} {m : ℕ}
    (hp : 0 < p) (hA : 0 < A) (hp_lo : A / (A ^ 2 + A + 1) ≤ p) :
    ∀ (stages : List MVStage) (l₀ s₀ l_f s_f : ℚ),
      (stages.head?.map fun st => (st.2.1, st.2.2.1)) = some (l₀, s₀) →
      (stages.getLast?.map fun st => (st.2.2.2.2.2.1, st.2.2.2.2.2.2)) = some (l_f, s_f) →
      checkMVChain p A m stages = true →
      ∀ {x : ℕ → ℝ}, (∀ n, 0 ≤ x n) →
      (∀ n, x (n + 3) = ((p : ℝ) + x (n + 2)) / ((A : ℝ) + x n)) →
      (∃ N, ∀ n ≥ N, (l₀ : ℝ) ≤ x n ∧ x n ≤ (s₀ : ℝ)) →
      ∃ N', ∀ n ≥ N', (l_f : ℝ) ≤ x n ∧ x n ≤ (s_f : ℝ)
  | [], _, _, _, _, hhead, _, _, _, _, _, _ => by simp at hhead
  | [(G, l, s, lm, sm, lp, sp)], l₀, s₀, l_f, s_f, hhead, hlast, hchk, x, hx_nn, hrec, ⟨N, hN⟩ => by
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhead
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlast
      rcases hhead with ⟨rfl, rfl⟩
      rcases hlast with ⟨rfl, rfl⟩
      exact ⟨N + m + 7, mv_box_step_sound hp hA hp_lo hchk hx_nn hrec hN⟩
  | (G, l, s, lm, sm, lp, sp) :: (G', l', s', lm', sm', lp', sp') :: rest,
      l₀, s₀, l_f, s_f, hhead, hlast, hchk, x, hx_nn, hrec, ⟨N, hN⟩ => by
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      simp only [checkMVChain, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hlink_d, hstep⟩, hrest⟩
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true hlink_d
      have hnext := mv_box_step_sound hp hA hp_lo hstep hx_nn hrec hN
      have hlast' : (((G', lp, sp, lm', sm', lp', sp') :: rest).getLast?.map
          fun st => (st.2.2.2.2.2.1, st.2.2.2.2.2.2)) = some (l_f, s_f) := by
        simpa using hlast
      exact mv_chain_sound hp hA hp_lo ((G', lp, sp, lm', sm', lp', sp') :: rest)
        lp sp l_f s_f rfl hlast' hrest hx_nn hrec ⟨N + m + 7, hnext⟩

/-! ### Plain Outward Interval Propagator for `D(T^m)_log` -/

def iv67LogJacStep (pI AI : Iv)
    (st : (Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :
    Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :=
  let zI := st.1
  let JI := st.2
  let uI := zI 0; let vI := zI 1; let wI := zI 2
  let numI := ivAdd pI wI
  let denI := ivAdd AI uI
  if 0 < uI.1 ∧ 0 < wI.1 ∧ 0 ≤ pI.1 ∧ 0 ≤ AI.1 ∧ 0 ≤ numI.1 ∧ 0 < denI.1 then
    let r0 := ivNeg (ivRatioSelf uI AI)
    let r2 := ivRatioSelf wI pI
    let nrow : Fin 3 → Iv := fun c => ivAdd (ivMul r0 (JI 0 c)) (ivMul r2 (JI 2 c))
    let nxtZ := ivDivPos numI denI
    some (![vI, wI, nxtZ], ![JI 1, JI 2, nrow])
  else
    none

def iv67LogJacIter (pI AI : Iv) :
    ℕ → (Fin 3 → Iv) → Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv))
  | 0, zI₀ =>
      let idJ : Fin 3 → Fin 3 → Iv := fun r c => if r = c then (ivScale, ivScale) else (0, 0)
      some (zI₀, idJ)
  | m + 1, zI₀ =>
      match iv67LogJacIter pI AI m zI₀ with
      | none => none
      | some st => iv67LogJacStep pI AI st

theorem iv67LogJacIter_sound {pI AI : Iv} {p A : ℝ}
    (hp : inIv pI p) (hA : inIv AI A) :
    ∀ (m : ℕ) (zI₀ : Fin 3 → Iv) (z₀ : Fin 3 → ℝ) (zI_m : Fin 3 → Iv) (JI_m : Fin 3 → Fin 3 → Iv),
      (∀ i, inIv (zI₀ i) (z₀ i)) →
      iv67LogJacIter pI AI m zI₀ = some (zI_m, JI_m) →
      (∀ i, inIv (zI_m i) (((case67StateMap p A)^[m] z₀) i)) ∧
      (∀ i j, inIv (JI_m i j) (case67LogJacMat p A m z₀ i j))
  | 0, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [iv67LogJacIter, Option.some.injEq, Prod.mk.injEq] at hiter
      rcases hiter with ⟨rfl, rfl⟩
      refine ⟨hz₀, fun i j => ?_⟩
      by_cases hij : i = j <;> simp [hij, case67LogJacMat, inIv]
  | m + 1, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [iv67LogJacIter] at hiter
      cases hm_eq : iv67LogJacIter pI AI m zI₀ with
      | none => rw [hm_eq] at hiter; simp at hiter
      | some st =>
        rw [hm_eq] at hiter
        obtain ⟨hz_m, hJ_m⟩ := iv67LogJacIter_sound hp hA m zI₀ z₀ st.1 st.2 hz₀ hm_eq
        dsimp only [iv67LogJacStep] at hiter
        split_ifs at hiter with hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hiter
        rcases hiter with ⟨rfl, rfl⟩
        rcases hg with ⟨hu0, hw0, hp0, hA0, hnum0, hden0⟩
        let zm := (case67StateMap p A)^[m] z₀
        have hr0 : inIv (ivNeg (ivRatioSelf (st.1 0) AI)) (case67LogJacRow p A zm 0) := by
          simpa [case67LogJacRow] using
            inIv_neg (inIv_ratioSelf hu0.le hA0 (by omega) (hz_m 0) hA)
        have hr2 : inIv (ivRatioSelf (st.1 2) pI) (case67LogJacRow p A zm 2) := by
          simpa [case67LogJacRow] using
            inIv_ratioSelf hw0.le hp0 (by omega) (hz_m 2) hp
        have hnxtZ : inIv (ivDivPos (ivAdd pI (st.1 2)) (ivAdd AI (st.1 0)))
            ((p + zm 2) / (A + zm 0)) :=
          inIv_divPos hnum0 hden0 (inIv_add hp (hz_m 2)) (inIv_add hA (hz_m 0))
        refine ⟨?_, ?_⟩
        · intro i
          rw [Function.iterate_succ_apply']
          fin_cases i
          · exact hz_m 1
          · exact hz_m 2
          · exact hnxtZ
        · intro i c
          fin_cases i
          · exact hJ_m 1 c
          · exact hJ_m 2 c
          · dsimp [case67LogJacMat]
            exact inIv_add (inIv_mul hr0 (hJ_m 0 c)) (inIv_mul hr2 (hJ_m 2 c))

def check67CellContraction (pI AI : Iv) (m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ)
    (zI₀ : Fin 3 → Iv) : Bool :=
  match iv67LogJacIter pI AI m zI₀ with
  | none => false
  | some (_, JI) =>
      decide (∀ r : Fin 3,
        (((ivAbsHi (JI r 0) * w 0 + ivAbsHi (JI r 1) * w 1 + ivAbsHi (JI r 2) * w 2 : ℤ) : ℚ) /
          ((ivScale * w r : ℤ) : ℚ)) ≤ κ)

def check67LogJacobianGrid (p A L U : ℚ) (G m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ) : Bool :=
  let pI := ratToIv p
  let AI := ratToIv A
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  decide (1 ≤ G ∧ 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2) &&
  (List.finRange G).all fun i =>
    (List.finRange G).all fun j =>
      (List.finRange G).all fun k =>
        check67CellContraction pI AI m w κ
          ![gridSubIv LN UN G i, gridSubIv LN UN G j, gridSubIv LN UN G k]

theorem case67_log_jacobian_grid_sound {p A L U : ℚ} {G m : ℕ} {w : Fin 3 → ℤ} {κ : ℚ}
    (hp : 0 < p) (hA : 0 < A) (hL : 0 < L) (hLU : L ≤ U)
    (hchk : check67LogJacobianGrid p A L U G m w κ = true) :
    ∀ u : Fin 3 → ℝ, (∀ i, Real.log (L : ℝ) ≤ u i ∧ u i ≤ Real.log (U : ℝ)) →
    ∀ i : Fin 3,
      (∑ j : Fin 3,
        |(fderiv ℝ
          (fun y : Fin 3 → ℝ =>
            Real.log (((case67StateMap (p : ℝ) (A : ℝ))^[m]
              (fun k => Real.exp (y k))) i)) u)
          (Pi.single j 1)| * (w j : ℝ)) / (w i : ℝ) ≤ (κ : ℝ) := by
  unfold check67LogJacobianGrid at hchk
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
  unfold check67CellContraction at hcell
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  let zI₀ : Fin 3 → Iv := ![gridSubIv LN UN G i0, gridSubIv LN UN G j0, gridSubIv LN UN G k0]
  cases hiter : iv67LogJacIter (ratToIv p) (ratToIv A) m zI₀ with
  | none =>
    change (match iv67LogJacIter (ratToIv p) (ratToIv A) m zI₀ with
      | none => false | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell; simp at hcell
  | some st =>
    change (match iv67LogJacIter (ratToIv p) (ratToIv A) m zI₀ with
      | none => false | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell
    have hrowQ := (of_decide_eq_true hcell) i
    have hzI₀_mem : ∀ r : Fin 3, inIv (zI₀ r) (z₀ r) := by
      intro r; fin_cases r
      · exact hi0
      · exact hj0
      · exact hk0
    obtain ⟨_, hJI_mem⟩ := iv67LogJacIter_sound (inIv_ratToIv p) (inIv_ratToIv A)
      m zI₀ z₀ st.1 st.2 hzI₀_mem hiter
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hfderiv_eq : ∀ j : Fin 3,
        (fderiv ℝ (fun y : Fin 3 → ℝ =>
          Real.log (((case67StateMap (p : ℝ) (A : ℝ))^[m]
            (fun k => Real.exp (y k))) i)) u) (Pi.single j 1) =
        case67LogJacMat (p : ℝ) (A : ℝ) m z₀ i j :=
      fun j => fderiv_case67_log_iterate_single hpR hAR m u i j
    have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have habs0 := inIv_abs_le (hJI_mem i 0)
    have habs1 := inIv_abs_le (hJI_mem i 1)
    have habs2 := inIv_abs_le (hJI_mem i 2)
    have hsum_le : (ivScale : ℝ) *
        (∑ j : Fin 3, |case67LogJacMat (p : ℝ) (A : ℝ) m z₀ i j| * (w j : ℝ)) ≤
        (ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
        (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
        (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ) := by
      rw [Fin.sum_univ_three]
      nlinarith [mul_le_mul_of_nonneg_right habs0 (hw_pos 0).le,
        mul_le_mul_of_nonneg_right habs1 (hw_pos 1).le,
        mul_le_mul_of_nonneg_right habs2 (hw_pos 2).le]
    have hrowR :
        ((ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
          (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
          (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ)) /
          ((ivScale : ℝ) * (w i : ℝ)) ≤ (κ : ℝ) := by
      exact_mod_cast hrowQ
    simp_rw [hfderiv_eq]
    calc
      (∑ j : Fin 3, |case67LogJacMat (p : ℝ) (A : ℝ) m z₀ i j| * (w j : ℝ)) / (w i : ℝ)
        = ((ivScale : ℝ) *
            (∑ j : Fin 3, |case67LogJacMat (p : ℝ) (A : ℝ) m z₀ i j| * (w j : ℝ))) /
            ((ivScale : ℝ) * (w i : ℝ)) := by
            rw [mul_div_mul_left _ _ hS_pos.ne']
      _ ≤ ((ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
            (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
            (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ)) /
            ((ivScale : ℝ) * (w i : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (mul_pos hS_pos (hw_pos i)).le
      _ ≤ (κ : ℝ) := hrowR

/-! ## 4. Certified Stage Lists & Unconditional GAS at `(A, p) = (3/5, 3/5)` (`x̄ = 1`) -/

def bm67PsiStages : List (ℚ × ℚ) := [
  (27/272, 49/9), (143/1000, 4131/1000), (99/500, 1853/500), (9/40, 653/200), (131/500, 3079/1000),
  (281/1000, 57/20), (77/250, 2743/1000), (161/500, 1301/500), (343/1000, 2533/1000), (177/500, 609/250),
  (371/1000, 2387/1000), (19/50, 463/200), (197/500, 2279/1000), (401/1000, 2223/1000), (413/1000, 2197/1000),
  (419/1000, 269/125), (429/1000, 213/100), (217/500, 419/200), (221/500, 2077/1000), (447/1000, 41/20),
  (227/500, 2033/1000), (229/500, 201/100), (58/125, 1997/1000), (117/250, 989/500), (473/1000, 393/200),
  (477/1000, 1949/1000), (481/1000, 1937/1000), (97/200, 77/40), (61/125, 1913/1000), (123/250, 238/125),
  (247/500, 473/250), (249/500, 943/500), (1/2, 937/500), (503/1000, 467/250), (101/200, 93/50),
  (127/250, 927/500), (51/100, 369/200), (513/1000, 46/25), (257/500, 1831/1000), (517/1000, 457/250),
  (259/500, 91/50), (521/1000, 1817/1000), (261/500, 1809/1000), (131/250, 903/500), (21/40, 1801/1000),
  (527/1000, 899/500)
]

def bm67MVStages1 : List MVStage := [
  (5, 527/1000, 899/500, 527/1000, 212/125, 141/250, 212/125),
  (5, 141/250, 212/125, 141/250, 1611/1000, 299/500, 1611/1000),
  (5, 299/500, 1611/1000, 299/500, 769/500, 63/100, 769/500),
  (5, 63/100, 769/500, 63/100, 737/500, 661/1000, 737/500),
  (5, 661/1000, 737/500, 661/1000, 177/125, 691/1000, 177/125)
]

def bm67MVStages2 : List MVStage := [
  (5, 691/1000, 177/125, 691/1000, 341/250, 18/25, 341/250),
  (5, 18/25, 341/250, 18/25, 1317/1000, 187/250, 1317/1000),
  (5, 187/250, 1317/1000, 187/250, 637/500, 31/40, 637/500),
  (5, 31/40, 637/500, 779/1000, 309/250, 801/1000, 309/250),
  (4, 801/1000, 309/250, 801/1000, 607/500, 102/125, 607/500)
]

def bm67MVStages3 : List MVStage := [
  (4, 102/125, 607/500, 102/125, 149/125, 833/1000, 149/125),
  (4, 833/1000, 149/125, 837/1000, 1171/1000, 106/125, 1171/1000),
  (4, 106/125, 1171/1000, 171/200, 1151/1000, 108/125, 1151/1000),
  (4, 108/125, 1151/1000, 873/1000, 283/250, 879/1000, 283/250),
  (4, 879/1000, 283/250, 89/100, 557/500, 447/500, 557/500)
]

def bm67MVStages4 : List MVStage := [
  (3, 447/500, 557/500, 897/1000, 221/200, 451/500, 221/200),
  (3, 451/500, 221/200, 907/1000, 219/200, 91/100, 219/200),
  (3, 91/100, 219/200, 229/250, 543/500, 459/500, 543/500),
  (3, 459/500, 543/500, 231/250, 1077/1000, 463/500, 1077/1000),
  (3, 463/500, 1077/1000, 933/1000, 267/250, 467/500, 267/250),
  (3, 467/500, 267/250, 941/1000, 1059/1000, 471/500, 1059/1000),
  (3, 471/500, 1059/1000, 949/1000, 1051/1000, 19/20, 1051/1000),
  (3, 19/20, 1051/1000, 239/250, 261/250, 239/250, 261/250)
]

theorem bm67_psi_ok : checkPsiChain (3/5) (3/5) bm67PsiStages = true := by decide +kernel
theorem bm67_mv1_ok : checkMVChain (3/5) (3/5) 7 bm67MVStages1 = true := by decide +kernel
theorem bm67_mv2_ok : checkMVChain (3/5) (3/5) 7 bm67MVStages2 = true := by decide +kernel
theorem bm67_mv3_ok : checkMVChain (3/5) (3/5) 7 bm67MVStages3 = true := by decide +kernel
theorem bm67_mv4_ok : checkMVChain (3/5) (3/5) 7 bm67MVStages4 = true := by decide +kernel

theorem bm67_grid_ok :
    check67LogJacobianGrid (3/5) (3/5) (239/250) (261/250) 4 8 ![10, 8, 9] (47/50) = true := by
  decide +kernel

theorem case67Eq_3div5_val : case67Eq (3 / 5 : ℝ) (3 / 5 : ℝ) = 1 := by
  unfold case67Eq
  have hrad : (1 - (3 / 5 : ℝ)) ^ 2 + 4 * (3 / 5 : ℝ) = (8 / 5 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  norm_num

/-- At `(A, p) = (3/5, 3/5)`, BOTH analytic criteria of `SchwarzianCriteria.lean` (3(a) negative-Schwarzian
and 3(b) three-piece quadratic) fail strictly. -/
theorem case67_3div5_analytic_criteria_fail :
    let p : ℝ := 3 / 5
    let A : ℝ := 3 / 5
    let ustar : ℝ := A + case67Eq p A
    let c₂ : ℝ := A ^ 2 * (p + 1)
    let c₁ : ℝ := A * p * (p + 1) + A ^ 2 * (p - A) - (p + 1) ^ 2
    let c₀ : ℝ := A * (p + 1) ^ 2
    ustar ^ 4 < p * ustar ^ 2 + 2 * (p + 1) * ustar + 3 * (p - A) ∧
    0 < c₁ ^ 2 - 4 * c₂ * c₀ ∧
    2 * c₂ * A < -c₁ ∧
    0 < c₂ * A ^ 2 + c₁ * A + c₀ := by
  dsimp only
  rw [case67Eq_3div5_val]
  norm_num

/-- Tight absorbing-box theorem at `(A, p) = (3/5, 3/5)`: every nonnegative solution eventually
enters and remains in `[239/250, 261/250]`. -/
theorem case67_3div5_tight_box {x : ℕ → ℝ}
    (hx_nn : ∀ n, 0 ≤ x n)
    (hrec : ∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) :
    ∃ N', ∀ n ≥ N', (239 / 250 : ℝ) ≤ x n ∧ x n ≤ (261 / 250 : ℝ) := by
  have hpQ : (0 : ℚ) < 3 / 5 := by norm_num
  have hp_loQ : (3 / 5 : ℚ) / ((3 / 5 : ℚ) ^ 2 + 3 / 5 + 1) ≤ 3 / 5 := by norm_num
  have hrecQ : ∀ n, x (n + 3) = (((3 / 5 : ℚ) : ℝ) + x (n + 2)) / (((3 / 5 : ℚ) : ℝ) + x n) := by
    simpa using hrec
  have hinit : ∃ N, ∀ n ≥ N, ((27 / 272 : ℚ) : ℝ) ≤ x n ∧ x n ≤ ((49 / 9 : ℚ) : ℝ) := by
    obtain ⟨hU, hL⟩ := case67_absorbing_box (by norm_num : (0 : ℝ) < 3 / 5)
      (by norm_num : (0 : ℝ) < 3 / 5) hx_nn hrec
    have hMval : case67Mmax (3 / 5 : ℝ) (3 / 5 : ℝ) = ((49 / 9 : ℚ) : ℝ) := by
      unfold case67Mmax; norm_num
    have hLval : case67Lmin (3 / 5 : ℝ) (3 / 5 : ℝ) = ((27 / 272 : ℚ) : ℝ) := by
      unfold case67Lmin; rw [hMval]; norm_num
    exact ⟨8, fun n hn => ⟨hLval ▸ hL n hn, hMval ▸ hU n (by omega)⟩⟩
  have h0 := psi_chain_sound hpQ hpQ hp_loQ bm67PsiStages (27/272) (49/9) (527/1000) (899/500)
    rfl rfl bm67_psi_ok hx_nn hrecQ hinit
  have h1 := mv_chain_sound hpQ hpQ hp_loQ bm67MVStages1 (527/1000) (899/500) (691/1000) (177/125)
    rfl rfl bm67_mv1_ok hx_nn hrecQ h0
  have h2 := mv_chain_sound hpQ hpQ hp_loQ bm67MVStages2 (691/1000) (177/125) (102/125) (607/500)
    rfl rfl bm67_mv2_ok hx_nn hrecQ h1
  have h3 := mv_chain_sound hpQ hpQ hp_loQ bm67MVStages3 (102/125) (607/500) (447/500) (557/500)
    rfl rfl bm67_mv3_ok hx_nn hrecQ h2
  have h4 := mv_chain_sound hpQ hpQ hp_loQ bm67MVStages4 (447/500) (557/500) (239/250) (261/250)
    rfl rfl bm67_mv4_ok hx_nn hrecQ h3
  simpa using h4

/-- **Certified Unconditional Global Asymptotic Stability at `(A, p) = (3/5, 3/5)` (`x̄ = 1`):**
For all nonnegative initial conditions `x₀, x₁, x₂ ≥ 0`, `x̄ = 1` is the unique nonnegative
equilibrium, is Lyapunov stable, and attracts every nonnegative solution at asymptotic geometric
rate `(47/50)^{1/8}`. -/
theorem case67_benchmark_3div5_gas :
    (∀ c : ℝ, 0 ≤ c → (c = ((3 / 5 : ℝ) + c) / ((3 / 5 : ℝ) + c) ↔ c = 1)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) →
      |x 0 - 1| < δ → |x 1 - 1| < δ → |x 2 - 1| < δ → ∀ n, |x n - 1| < ε) ∧
    (∀ x : ℕ → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
      (∀ n, x (n + 3) = ((3 / 5 : ℝ) + x (n + 2)) / ((3 / 5 : ℝ) + x n)) →
      Tendsto x atTop (𝓝 1) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |x n - 1| ≤ C₀ * (((47 : ℝ) / 50) ^ ((1 : ℝ) / 8)) ^ n) := by
  have hp : (0 : ℝ) < 3 / 5 := by norm_num
  have habsorb_state : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3,
        ((239 / 250 : ℚ) : ℝ) ≤ ((case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ))^[n] z₀) i ∧
        ((case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ))^[n] z₀) i ≤ ((261 / 250 : ℚ) : ℝ) := by
    intro z₀ hz₀
    let xseq : ℕ → ℝ := fun n => ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n] z₀) 0
    have hxseq_iter : ∀ n : ℕ,
        (case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n] z₀ = ![xseq n, xseq (n + 1), xseq (n + 2)] := by
      intro n
      have h1 : xseq (n + 1) = ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n] z₀) 1 := by
        show ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n + 1] z₀) 0 = _
        rw [Function.iterate_succ_apply']; rfl
      have h2 : xseq (n + 2) = ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n] z₀) 2 := by
        show ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[(n + 1) + 1] z₀) 0 = _
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
      ext i; fin_cases i
      · rfl
      · exact h1.symm
      · exact h2.symm
    have hx_nn : ∀ n, 0 ≤ xseq n := fun n =>
      (iterate_pos_octant (case67StateMap_pos hp hp) n z₀ hz₀ 0).le
    have hx_rec : ∀ n, xseq (n + 3) = ((3 / 5 : ℝ) + xseq (n + 2)) / ((3 / 5 : ℝ) + xseq n) := by
      intro n
      have h3 : xseq (n + 3) = ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n + 1] z₀) 2 := by
        have := congrFun (hxseq_iter (n + 1)) 2
        simpa [Nat.add_assoc] using this.symm
      rw [h3, Function.iterate_succ_apply', hxseq_iter n]; rfl
    obtain ⟨N', hN'⟩ := case67_3div5_tight_box hx_nn hx_rec
    refine ⟨N', fun n hn i => ?_⟩
    have hcast : case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) =
        case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ) := by norm_num
    rw [hcast, hxseq_iter n]
    fin_cases i
    · simpa using hN' n hn
    · simpa using hN' (n + 1) (by omega)
    · simpa using hN' (n + 2) (by omega)
  have hjac := case67_log_jacobian_grid_sound (by norm_num : (0 : ℚ) < 3 / 5)
    (by norm_num : (0 : ℚ) < 3 / 5) (by norm_num : (0 : ℚ) < 239 / 250)
    (by norm_num : (239 / 250 : ℚ) ≤ 261 / 250) bm67_grid_ok
  have hwR : ∀ i : Fin 3, (0 : ℝ) < ((![10, 8, 9] : Fin 3 → ℤ) i : ℝ) := by
    intro i; fin_cases i <;> norm_num
  have hfixed : case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) (fun _ => 1) = fun _ => 1 := by
    have hf := case67StateMap_fixed hp hp
    rw [case67Eq_3div5_val] at hf
    simpa using hf
  obtain ⟨hglobal, hlyap⟩ := eventual_log_box_jacobian_gas
    (T := case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ))
    (xbar := 1) (L := ((239 / 250 : ℚ) : ℝ)) (U := ((261 / 250 : ℚ) : ℝ))
    (κ := ((47 / 50 : ℚ) : ℝ)) (m := 8) (w := fun i => ((![10, 8, 9] : Fin 3 → ℤ) i : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwR
    (by
      have hc : case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) =
          case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ) := by norm_num
      rw [hc]; exact case67StateMap_pos hp hp)
    (by
      have hc : case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) =
          case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ) := by norm_num
      rw [hc]; exact case67StateMap_contDiffOn hp)
    hfixed habsorb_state hjac
  have hcastT : case67StateMap ((3 / 5 : ℚ) : ℝ) ((3 / 5 : ℚ) : ℝ) =
      case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ) := by norm_num
  rw [hcastT] at hglobal hlyap
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [case67Eq_iff hp hp hc, case67Eq_3div5_val]
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun x _ _ _ hrec d0 d1 d2 n => ?_⟩
    have d0' : |x 0 - 1| < δ := lt_of_lt_of_le d0 (min_le_left _ _)
    have d1' : |x 1 - 1| < δ := lt_of_lt_of_le d1 (min_le_left _ _)
    have d2' : |x 2 - 1| < δ := lt_of_lt_of_le d2 (min_le_left _ _)
    have hx0_pos : 0 < x 0 := by linarith [(abs_lt.mp (lt_of_lt_of_le d0 (min_le_right _ _))).1]
    have hx1_pos : 0 < x 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le d1 (min_le_right _ _))).1]
    have hx2_pos : 0 < x 2 := by linarith [(abs_lt.mp (lt_of_lt_of_le d2 (min_le_right _ _))).1]
    let z₀ : Fin 3 → ℝ := ![x 0, x 1, x 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> assumption
    have hz₀_close : ∀ i, |z₀ i - 1| < δ := by intro i; fin_cases i <;> assumption
    have hout := hδ z₀ hz₀_pos hz₀_close n 0
    rw [case67StateMap_orbit_iterate hrec n] at hout
    exact hout
  · intro x hx0 hx1 hx2 hrec
    -- Shift by 3 so initial triple `(x 3, x 4, x 5)` is strictly positive!
    have hx_nn : ∀ n, 0 ≤ x n := by
      intro n
      induction' n using Nat.strong_induction_on with n ih
      match n with
      | 0 => exact hx0
      | 1 => exact hx1
      | 2 => exact hx2
      | r + 3 =>
        rw [hrec r]
        have := ih r (by omega); have := ih (r + 2) (by omega); positivity
    have hx_pos3 : ∀ n ≥ 3, 0 < x n := by
      intro n hn
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
      rw [hrec r]
      have := hx_nn r; have := hx_nn (r + 2); positivity
    let y : ℕ → ℝ := fun n => x (n + 3)
    have hy_rec : ∀ n, y (n + 3) = ((3 / 5 : ℝ) + y (n + 2)) / ((3 / 5 : ℝ) + y n) :=
      fun n => hrec (n + 3)
    let z₀ : Fin 3 → ℝ := ![y 0, y 1, y 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by
      intro i; fin_cases i
      · exact hx_pos3 3 (by omega)
      · exact hx_pos3 4 (by omega)
      · exact hx_pos3 5 (by omega)
    obtain ⟨htend, C₀, hC₀, N₁, hrate⟩ := hglobal z₀ hz₀_pos
    have hy_tend : Tendsto y atTop (𝓝 1) := by
      have h0 := (tendsto_pi_nhds.mp htend) 0
      have hEq : (fun n => ((case67StateMap (3 / 5 : ℝ) (3 / 5 : ℝ))^[n] z₀) 0) = y := by
        ext n; rw [case67StateMap_orbit_iterate hy_rec n]; rfl
      rwa [hEq] at h0
    have hx_tend : Tendsto x atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 3).mp hy_tend
    let ρ : ℝ := (((47 : ℝ) / 50) ^ ((1 : ℝ) / 8))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
    have hρ_cast : (((47 / 50 : ℚ) : ℝ) ^ ((1 : ℝ) / (8 : ℕ))) = ρ := by norm_num [ρ]
    refine ⟨hx_tend, C₀ * (ρ ^ 3)⁻¹, by positivity, N₁ + 3, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hb := hrate k (by omega) 0
    rw [case67StateMap_orbit_iterate hy_rec k, hρ_cast] at hb
    dsimp [y] at hb
    calc
      |x (k + 3) - 1| ≤ C₀ * ρ ^ k := hb
      _ = (C₀ * (ρ ^ 3)⁻¹) * ρ ^ (k + 3) := by
          rw [pow_add]
          field_simp [hρ_pos.ne']

end Case67GlobalStability
