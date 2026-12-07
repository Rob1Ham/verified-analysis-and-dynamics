/-
# Eventual Convex Log-Box Contraction, Saddle Crossing, and Super-Threshold Thompson Basin

This module establishes:
1. **Eventual Convex Log-Box Contraction Principle (without forward box invariance):**
   For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` with positive equilibrium `(ȳ, ȳ, ȳ)` and compact box
   `[L, U]³` (`0 < L < ȳ < U`), if every positive orbit eventually enters and stays in `[L, U]³`
   and `(T^[m])_log` satisfies `sup_{u ∈ [ln L, ln U]³} ‖D(T^[m])_log(u)‖_{∞, w} ≤ κ < 1` for
   positive weights `w_i > 0` (**without** requiring `T([L, U]³) ⊆ [L, U]³` on off-orbit corners),
   then `(ȳ, ȳ, ȳ)` is globally asymptotically stable on `(0, ∞)³` with asymptotic geometric
   rate `κ^{1/m}` and is Lyapunov stable.
2. **Local Symmetric Thompson-Ball Basin Principle:**
   If `sup_{u ∈ [ln(ȳ/ρ), ln(ȳ·ρ)]³} ‖D(T^[m])_log(u)‖_∞ ≤ κ < 1` (`ρ > 1`), then `[ȳ/ρ, ȳ·ρ]³` is
   forward-invariant under `T^[m]`, every orbit initialized in `[ȳ/ρ, ȳ·ρ]³` converges to `(ȳ, ȳ, ȳ)`
   with block geometric decay `|(T^[q m] z₀)_i - ȳ| ≤ (ȳ ρ ln ρ) κ^q`, and `(ȳ, ȳ, ȳ)` is
   nonlinearly Lyapunov stable.
3. **Kernel-Checked Multi-Step Tail Tightening & `D(T^m)_log` Contraction Certificates (`decide +kernel`):**
   * **Unconditional GAS at the Spurious Saddle Boundary `(g, b) = (1/4, 1/2)`** (`ȳ = 5/6`, where
     `m_exact(1/4, 1/2) = 1/4 = g` hits the spurious one-step `M–m` fixed pair `[1/4, 2]`), with
     asymptotic geometric rate `(1/5)^{1/6}`.
   * **Unconditional GAS Strictly Beyond `m_exact = g` at `(g, b) = (2/5, 3/4)`** (`ȳ = 4/5`, where
     `m_exact(2/5, 3/4) = 64/225 < 2/5 = g` strictly encloses the spurious saddle `[2/5, 4/3]`),
     with asymptotic geometric rate `(1/5)^{1/6}`.
   * **Certified Macroscopic Thompson Basin & Lyapunov Stability Above `1 + √2` at `(g, b) = (1/2, 5/2)`**
     (`b = 5/2 > 1 + √2`, `g_crit(5/2) < 1/2`, Camouzis & Ladas Conjecture 5.99.2 regime `(5.99.3)`,
     `ȳ = 3/7`), on the explicit rational cube `[8/21, 27/56]³ = [(3/7)/(9/8), (3/7)·(9/8)]³`.
-/
import Case99Subcritical.LinearStabilityAndGeometry
import Case99Subcritical.AsymptoticBoundsAndAlgebraicGAS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace Case99Subcritical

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

/-! ## 2. Eventual Convex Log-Box Contraction Principle & Local Thompson-Ball Basin -/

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
          have h0q : (0 : ℝ) ^ q = 0 := zero_pow (by omega)
          rw [h0q, zero_mul] at h1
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
          _ ≤ w_max * r₀ :=
              mul_le_mul (hw_le_max i) hu (wInfNorm_nonneg hw (u - ubar)) hw_max_pos.le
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
        _ ≤ w_max * r₀ :=
            mul_le_mul (hw_le_max i) hnorm_n (wInfNorm_nonneg hw (u n - ubar)) hw_max_pos.le
    calc
      |(T^[n] z₀) i - xbar| ≤ U * |u n i - ubar i| := hlip_exp
      _ ≤ U * (w_max * r₀) := mul_le_mul_of_nonneg_left hcoord hU.le
      _ < ε := hr₀_eps

/-- **1D Mean-Value Bridge on Convex Log-Boxes:**
If `G : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is differentiable at every point of `Q = [a, b]³` and its
partial-derivative matrix satisfies
`∀ p ∈ Q, ∀ i, (∑ j, |(fderiv ℝ (fun y => G y i) p) (Pi.single j 1)| * w j) / w i ≤ κ`,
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

/-- **Eventual Convex Log-Box Contraction Principle — `C¹` Log-Jacobian Form:**
For any `C¹` map `T : (0, ∞)³ → (0, ∞)³` with equilibrium `(x̄, x̄, x̄)`, if every positive orbit
eventually enters and stays in `[L, U]³` (`0 < L < x̄ < U`) and
`sup_{u ∈ [ln L, ln U]³} ‖D(T^[m])_log(u)‖_{∞, w} ≤ κ < 1`, then `(x̄, x̄, x̄)` is globally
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

/-- **Local Symmetric Thompson-Ball Contraction Basin Principle:**
If `T : (0, ∞)³ → (0, ∞)³` is `C¹` with fixed point `(x̄, x̄, x̄)` (`x̄ > 0`), `ρ > 1`, `m ≥ 1`,
`0 ≤ κ < 1`, and `sup_{u ∈ [ln(x̄/ρ), ln(x̄·ρ)]³} ‖D(T^[m])_log(u)‖_∞ ≤ κ`, then:
1. `[x̄/ρ, x̄·ρ]³` is forward-invariant under `T^[m]`, every orbit initialized in `[x̄/ρ, x̄·ρ]³`
   converges to `(x̄, x̄, x̄)`, and `|(T^[q m] z₀)_i - x̄| ≤ (x̄ ρ ln ρ) κ^q` for all `q ≥ 0`;
2. `(x̄, x̄, x̄)` is nonlinearly Lyapunov stable. -/
theorem local_log_ball_jacobian_basin
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {xbar ρ κ : ℝ} {m : ℕ}
    (hxbar : 0 < xbar) (hρ : 1 < ρ) (hm : 1 ≤ m) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hpos : ∀ z, (∀ i, 0 < z i) → ∀ i, 0 < T z i)
    (hc1 : ContDiffOn ℝ 1 T {z | ∀ i, 0 < z i})
    (heq : T (fun _ => xbar) = fun _ => xbar)
    (hjac : ∀ u : Fin 3 → ℝ,
      (∀ i, Real.log (xbar / ρ) ≤ u i ∧ u i ≤ Real.log (xbar * ρ)) → ∀ i : Fin 3,
      ∑ j : Fin 3,
        |(fderiv ℝ (fun y => Real.log ((T^[m] (fun k => Real.exp (y k))) i)) u)
          (Pi.single j 1)| ≤ κ) :
    let L := xbar / ρ
    let U := xbar * ρ
    (∀ z₀ : Fin 3 → ℝ, (∀ i, L ≤ z₀ i ∧ z₀ i ≤ U) →
      (∀ q : ℕ, ∀ i : Fin 3, L ≤ (T^[q * m] z₀) i ∧ (T^[q * m] z₀) i ≤ U) ∧
      (∀ q : ℕ, ∀ i : Fin 3, |(T^[q * m] z₀) i - xbar| ≤ (U * Real.log ρ) * κ ^ q) ∧
      Tendsto (fun n => T^[n] z₀) atTop (𝓝 (fun _ => xbar))) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      (∀ i, |z₀ i - xbar| < δ) → ∀ n : ℕ, ∀ i : Fin 3, |(T^[n] z₀) i - xbar| < ε) := by
  intro L U
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  have hL : 0 < L := div_pos hxbar hρ_pos
  have hU : 0 < U := mul_pos hxbar hρ_pos
  have hLx : L < xbar := (div_lt_iff₀ hρ_pos).mpr (by nlinarith)
  have hxU : xbar < U := by dsimp [U]; nlinarith
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlogL : Real.log L = Real.log xbar - Real.log ρ := Real.log_div hxbar.ne' hρ_pos.ne'
  have hlogU : Real.log U = Real.log xbar + Real.log ρ := Real.log_mul hxbar.ne' hρ_pos.ne'
  let w1 : Fin 3 → ℝ := fun _ => 1
  have hw1 : ∀ i, 0 < w1 i := fun _ => zero_lt_one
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
  have hjac_w1 : ∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) → ∀ i : Fin 3,
      (∑ j : Fin 3, |(fderiv ℝ (fun y => G y i) u) (Pi.single j 1)| * w1 j) / w1 i ≤ κ := by
    intro u hu i
    simpa [w1, G] using hjac u hu i
  have hlip := wInfNorm_lipschitz_of_fderiv_bound (G := G)
    (a := Real.log L) (b := Real.log U) hw1 (fun p _ => hdiffG p) hjac_w1
  let zbar : Fin 3 → ℝ := fun _ => xbar
  let ubar : Fin 3 → ℝ := fun _ => Real.log xbar
  have hubar_box : ∀ i : Fin 3, Real.log L ≤ ubar i ∧ ubar i ≤ Real.log U :=
    fun _ => ⟨by rw [hlogL]; dsimp [ubar]; linarith, by rw [hlogU]; dsimp [ubar]; linarith⟩
  have hexp_ubar : (fun j : Fin 3 => Real.exp (ubar j)) = zbar := by
    ext j; exact Real.exp_log hxbar
  have hbox_iff_norm : ∀ u : Fin 3 → ℝ,
      (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) ↔ wInfNorm w1 (u - ubar) ≤ Real.log ρ := by
    intro u
    rw [wInfNorm_le_iff]
    constructor
    · intro hu i
      obtain ⟨h1, h2⟩ := hu i
      rw [hlogL] at h1; rw [hlogU] at h2
      dsimp [w1, ubar]
      rw [div_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hnorm i
      have hi := hnorm i
      dsimp [w1, ubar] at hi
      rw [div_one] at hi
      obtain ⟨h1, h2⟩ := abs_le.mp hi
      rw [hlogL, hlogU]
      exact ⟨by linarith, by linarith⟩
  have hstep_log : ∀ u : Fin 3 → ℝ, (∀ i, Real.log L ≤ u i ∧ u i ≤ Real.log U) →
      wInfNorm w1 (G u - ubar) ≤ κ * wInfNorm w1 (u - ubar) := by
    intro u hu
    rw [wInfNorm_le_iff]
    intro i
    have h1 := hlip u ubar hu hubar_box i
    have hG_ubar : G ubar i = ubar i := by
      dsimp [G, ubar]
      rw [hexp_ubar, iterate_fixed heq m]
    simpa [hG_ubar] using h1
  refine ⟨?_, ?_⟩
  · -- Part 1: Forward `T^[m]`-invariance, block geometric rate, and full orbit convergence
    intro z₀ hz₀
    have hz₀_pos : ∀ i, 0 < z₀ i := fun i => lt_of_lt_of_le hL (hz₀ i).1
    let u : ℕ → Fin 3 → ℝ := fun n i => Real.log ((T^[n] z₀) i)
    have hexp_u : ∀ n, (fun j => Real.exp (u n j)) = T^[n] z₀ := by
      intro n; ext j
      exact Real.exp_log (iterate_pos_octant hpos n z₀ hz₀_pos j)
    have hu0_norm : wInfNorm w1 (u 0 - ubar) ≤ Real.log ρ := by
      rw [← hbox_iff_norm]
      intro i
      obtain ⟨b1, b2⟩ := hz₀ i
      exact ⟨Real.log_le_log hL b1, Real.log_le_log (hz₀_pos i) b2⟩
    have hind_q : ∀ q : ℕ, wInfNorm w1 (u (q * m) - ubar) ≤ κ ^ q * Real.log ρ := by
      intro q
      induction q with
      | zero => simpa using hu0_norm
      | succ q ih =>
        have hκq_le1 : κ ^ q ≤ 1 := pow_le_one₀ hκ0 hκ1.le
        have hbox_q : ∀ i, Real.log L ≤ u (q * m) i ∧ u (q * m) i ≤ Real.log U :=
          (hbox_iff_norm _).mpr (ih.trans (by nlinarith))
        have hstep := hstep_log (u (q * m)) hbox_q
        have hGu : G (u (q * m)) = u ((q + 1) * m) := by
          ext i
          dsimp [G, u]
          have hm_eq : m + q * m = (q + 1) * m := by ring
          rw [hexp_u (q * m), ← Function.iterate_add_apply, hm_eq]
        rw [hGu] at hstep
        calc
          wInfNorm w1 (u ((q + 1) * m) - ubar)
            ≤ κ * wInfNorm w1 (u (q * m) - ubar) := hstep
          _ ≤ κ * (κ ^ q * Real.log ρ) := mul_le_mul_of_nonneg_left ih hκ0
          _ = κ ^ (q + 1) * Real.log ρ := by ring
    have hinv_q : ∀ q : ℕ, ∀ i : Fin 3, L ≤ (T^[q * m] z₀) i ∧ (T^[q * m] z₀) i ≤ U := by
      intro q i
      have hκq_le1 : κ ^ q ≤ 1 := pow_le_one₀ hκ0 hκ1.le
      have hbox_q := ((hbox_iff_norm _).mpr ((hind_q q).trans (by nlinarith))) i
      have hpos_qm := iterate_pos_octant hpos (q * m) z₀ hz₀_pos i
      constructor
      · have := Real.exp_le_exp.mpr hbox_q.1
        rwa [Real.exp_log hL, Real.exp_log hpos_qm] at this
      · have := Real.exp_le_exp.mpr hbox_q.2
        rwa [Real.exp_log hpos_qm, Real.exp_log hU] at this
    have hrate_q : ∀ q : ℕ, ∀ i : Fin 3,
        |(T^[q * m] z₀) i - xbar| ≤ (U * Real.log ρ) * κ ^ q := by
      intro q i
      have hpos_qm := iterate_pos_octant hpos (q * m) z₀ hz₀_pos i
      have hlip_exp := abs_sub_le_mul_abs_log_sub hpos_qm (hinv_q q i).2 hxbar hxU.le
      have hcoord : |u (q * m) i - ubar i| ≤ κ ^ q * Real.log ρ := by
        have h1 := abs_le_mul_wInfNorm hw1 (u (q * m) - ubar) i
        dsimp [w1] at h1
        linarith [hind_q q]
      calc
        |(T^[q * m] z₀) i - xbar| ≤ U * |u (q * m) i - ubar i| := hlip_exp
        _ ≤ U * (κ ^ q * Real.log ρ) := mul_le_mul_of_nonneg_left hcoord hU.le
        _ = (U * Real.log ρ) * κ ^ q := by ring
    refine ⟨hinv_q, hrate_q, ?_⟩
    -- Lift `T^[q * m] z₀ → zbar` to `T^[n] z₀ → zbar` across residues `0 ≤ r < m`
    have hlim_block : Tendsto (fun q : ℕ => T^[q * m] z₀) atTop (𝓝 zbar) := by
      rw [tendsto_pi_nhds]
      intro i
      have h0 : Tendsto (fun q : ℕ => (U * Real.log ρ) * κ ^ q) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).const_mul (U * Real.log ρ)
      rw [Metric.tendsto_atTop] at h0 ⊢
      intro ε hε
      obtain ⟨Q₀, hQ₀⟩ := h0 ε hε
      refine ⟨Q₀, fun q hq => ?_⟩
      have h1 := hrate_q q i
      have h2 := hQ₀ q hq
      have hnn : 0 ≤ (U * Real.log ρ) * κ ^ q := mul_nonneg (by positivity) (pow_nonneg hκ0 q)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 h2
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_r : ∀ r : ℕ, ∃ δ_r > 0, ∀ z : Fin 3 → ℝ,
        dist z zbar < δ_r → dist (T^[r] z) zbar < ε := by
      intro r
      have hc : ContinuousAt (T^[r]) zbar :=
        (continuousOn_iterate_pos_octant hpos hc1.continuousOn r).continuousAt
          (isOpen_pos_octant.mem_nhds fun _ => hxbar)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ_r, hδ_pos, hδ⟩ := hc ε hε
      refine ⟨δ_r, hδ_pos, fun z hz => ?_⟩
      have hfix : T^[r] zbar = zbar := iterate_fixed heq r
      rw [← hfix]
      exact hδ hz
    choose δ_fn hδ_pos hδ_spec using hcont_r
    let δ_min := (Finset.range m).inf' ⟨0, Finset.mem_range.mpr hm⟩ δ_fn
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun r _ => hδ_pos r
    obtain ⟨Q₀, hQ₀⟩ := (Metric.tendsto_atTop.mp hlim_block) δ_min hδ_min_pos
    refine ⟨Q₀ * m, fun n hn => ?_⟩
    let q := n / m
    let r := n % m
    have hr_lt : r < m := Nat.mod_lt n hm
    have hq_ge : Q₀ ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by linarith [Nat.mul_comm Q₀ m])
    have hn_eq : T^[n] z₀ = T^[r] (T^[q * m] z₀) := by
      have hdm : m * q + r = n := Nat.div_add_mod n m
      conv_lhs => rw [← hdm, add_comm, Function.iterate_add_apply, mul_comm]
    rw [hn_eq]
    exact hδ_spec r (T^[q * m] z₀)
      (lt_of_lt_of_le (hQ₀ q hq_ge) (Finset.inf'_le δ_fn (Finset.mem_range.mpr hr_lt)))
  · -- Part 2: Nonlinear Lyapunov stability
    intro ε hε
    obtain ⟨r₀, hr₀_def⟩ : ∃ r₀, r₀ = min (Real.log ρ) (ε / (2 * U)) := ⟨_, rfl⟩
    have hr₀_pos : 0 < r₀ := by rw [hr₀_def]; exact lt_min hlogρ (by positivity)
    have hr₀_le1 : r₀ ≤ Real.log ρ := by rw [hr₀_def]; exact min_le_left _ _
    have hr₀_le2 : r₀ ≤ ε / (2 * U) := by rw [hr₀_def]; exact min_le_right _ _
    have hr₀_eps : U * r₀ < ε := by
      have : 2 * U * r₀ ≤ ε := (le_div_iff₀' (by positivity : 0 < 2 * U)).mp hr₀_le2
      nlinarith [mul_pos hU hr₀_pos]
    obtain ⟨η, hη_def⟩ : ∃ η, η = min (min (xbar - L) (U - xbar)) (L * r₀) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      rw [hη_def]; exact lt_min (lt_min (sub_pos.mpr hLx) (sub_pos.mpr hxU)) (by positivity)
    have hη1 : η ≤ xbar - L := by rw [hη_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hη3 : η ≤ L * r₀ := by rw [hη_def]; exact min_le_right _ _
    have hcont_j : ∀ j : ℕ, ∃ δ_j > 0, ∀ z₀ : Fin 3 → ℝ,
        (∀ i, |z₀ i - xbar| < δ_j) → ∀ i, |(T^[j] z₀) i - xbar| < η := by
      intro j
      have hc : ContinuousAt (T^[j]) zbar :=
        (continuousOn_iterate_pos_octant hpos hc1.continuousOn j).continuousAt
          (isOpen_pos_octant.mem_nhds fun _ => hxbar)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ_j, hδ_pos, hδ⟩ := hc η hη_pos
      refine ⟨δ_j, hδ_pos, fun z₀ hz₀ i => ?_⟩
      have hdist : dist z₀ zbar < δ_j := by
        rw [dist_pi_lt_iff hδ_pos]
        intro k; simpa [zbar, Real.dist_eq] using hz₀ k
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
    have hbase : ∀ j < m, wInfNorm w1 (u j - ubar) ≤ r₀ := by
      intro j hj
      have hj_mem : j ∈ Finset.range m := Finset.mem_range.mpr hj
      have hclose_j : ∀ i, |(T^[j] z₀) i - xbar| < η :=
        hδ_spec j z₀ fun i => lt_of_lt_of_le (hz₀_close i) (Finset.inf'_le δ_fn hj_mem)
      rw [wInfNorm_le_iff]
      intro i
      dsimp [w1]
      rw [div_one]
      have habs := abs_lt.mp (hclose_j i)
      have hgeL : L ≤ (T^[j] z₀) i := by linarith
      have hlog_le := abs_log_sub_le_div_abs_sub hL hgeL hLx.le
      exact hlog_le.trans ((div_le_div_of_nonneg_right (hclose_j i).le hL.le).trans
        ((div_le_iff₀' hL).mpr hη3))
    have hind : ∀ (q : ℕ) (j : ℕ), j < m → wInfNorm w1 (u (j + q * m) - ubar) ≤ r₀ := by
      intro q
      induction q with
      | zero => intro j hj; simpa using hbase j hj
      | succ q ih =>
        intro j hj
        have hprev := ih j hj
        have hu_prev : ∀ i, Real.log L ≤ u (j + q * m) i ∧ u (j + q * m) i ≤ Real.log U :=
          (hbox_iff_norm _).mpr (hprev.trans hr₀_le1)
        have hstep := hstep_log (u (j + q * m)) hu_prev
        have hGu : G (u (j + q * m)) = u (j + (q + 1) * m) := by
          ext i; dsimp [G, u]
          have hm_eq : m + (j + q * m) = j + (q + 1) * m := by ring
          rw [hexp_u (j + q * m), ← Function.iterate_add_apply, hm_eq]
        rw [hGu] at hstep
        calc
          wInfNorm w1 (u (j + (q + 1) * m) - ubar) ≤ κ * r₀ :=
            hstep.trans (mul_le_mul_of_nonneg_left hprev hκ0)
          _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right hκ1.le hr₀_pos.le
          _ = r₀ := one_mul r₀
    intro n i
    let q := n / m
    let j := n % m
    have hj : j < m := Nat.mod_lt n hm
    have hn_eq : n = j + q * m := by
      have hdm : m * q + j = n := Nat.div_add_mod n m
      linarith
    have hnorm_n : wInfNorm w1 (u n - ubar) ≤ r₀ := by rw [hn_eq]; exact hind q j hj
    have hbox_n := ((hbox_iff_norm _).mpr (hnorm_n.trans hr₀_le1)) i
    have hznU : (T^[n] z₀) i ≤ U := by
      have := Real.exp_le_exp.mpr hbox_n.2
      rwa [Real.exp_log (iterate_pos_octant hpos n z₀ hz₀_pos i), Real.exp_log hU] at this
    have hlip_exp := abs_sub_le_mul_abs_log_sub
      (iterate_pos_octant hpos n z₀ hz₀_pos i) hznU hxbar hxU.le
    have hcoord : |u n i - ubar i| ≤ r₀ := by
      have h1 := abs_le_mul_wInfNorm hw1 (u n - ubar) i
      dsimp [w1] at h1; linarith
    calc
      |(T^[n] z₀) i - xbar| ≤ U * |u n i - ubar i| := hlip_exp
      _ ≤ U * r₀ := mul_le_mul_of_nonneg_left hcoord hU.le
      _ < ε := hr₀_eps

/-! ## 3. Exact `m`-Step Log-Jacobian Chain Rule for Equation #99 -/

/-- Exact `m`-step log-Jacobian matrix `D(T^[m])_log(u)` computed along the positive orbit
starting at `z = exp u`. -/
def case99LogJacMat (g b : ℝ) : ℕ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ
  | 0, _ => fun i j => if i = j then 1 else 0
  | m + 1, z =>
      let zm := (case99StateMap g b)^[m] z
      let r := case99LogJacRow g b zm
      let J := case99LogJacMat g b m z
      ![J 1, J 2, fun c => r 0 * J 0 c + r 1 * J 1 c + r 2 * J 2 c]

theorem hasFDerivAt_case99_log_iterate {g b : ℝ}
    (hg : 0 < g) (hb : 0 < b) (m : ℕ) (u : Fin 3 → ℝ) :
    let z0 : Fin 3 → ℝ := fun k => Real.exp (u k)
    let J := case99LogJacMat g b m z0
    ∀ i : Fin 3, HasFDerivAt
      (fun y : Fin 3 → ℝ => Real.log (((case99StateMap g b)^[m] (fun k => Real.exp (y k))) i))
      (rowCLM (J i)) u := by
  intro z0
  induction m with
  | zero =>
    intro J i
    have hEq : (fun y : Fin 3 → ℝ =>
        Real.log (((case99StateMap g b)^[0] (fun k => Real.exp (y k))) i)) =
        fun y : Fin 3 → ℝ => y i := by
      ext y; simp [Real.log_exp]
    rw [hEq]
    have hp := (projCLM i).hasFDerivAt (x := u)
    refine hp.congr_fderiv ?_
    ext h
    simp [J, case99LogJacMat, rowCLM_apply]
  | succ m ih =>
    intro J i
    let Gm : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y k =>
      Real.log (((case99StateMap g b)^[m] (fun r => Real.exp (y r))) k)
    let Jm := case99LogJacMat g b m z0
    have hGm_pi : HasFDerivAt Gm (ContinuousLinearMap.pi fun k => rowCLM (Jm k)) u :=
      hasFDerivAt_pi.mpr ih
    have hGm_eq_exp : ∀ y : Fin 3 → ℝ,
        (fun k => Real.exp (Gm y k)) = (case99StateMap g b)^[m] (fun r => Real.exp (y r)) := by
      intro y; ext k
      exact Real.exp_log (iterate_pos_octant (case99StateMap_pos hg hb) m _
        (fun r => Real.exp_pos (y r)) k)
    fin_cases i
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 0))
        (rowCLM (J 0)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 0)) =
          fun y => Gm y 1 := by
        ext y
        rw [Function.iterate_succ_apply']
        dsimp [case99StateMap, Gm]
      rw [hEq]
      simpa [J, case99LogJacMat, Jm] using ih 1
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 1))
        (rowCLM (J 1)) u
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 1)) =
          fun y => Gm y 2 := by
        ext y
        rw [Function.iterate_succ_apply']
        dsimp [case99StateMap, Gm]
      rw [hEq]
      simpa [J, case99LogJacMat, Jm] using ih 2
    · change HasFDerivAt
        (fun y : Fin 3 → ℝ => Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 2))
        (rowCLM (J 2)) u
      let T2_log : (Fin 3 → ℝ) → ℝ := fun w =>
        Real.log ((0 + 1 * Real.exp (w 0) + g * Real.exp (w 1) + 0 * Real.exp (w 2)) /
          (0 + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + b * Real.exp (w 2)))
      have hEq : (fun y : Fin 3 → ℝ =>
          Real.log (((case99StateMap g b)^[m + 1] (fun k => Real.exp (y k))) 2)) =
          T2_log ∘ Gm := by
        ext y
        rw [Function.comp_apply, Function.iterate_succ_apply', ← hGm_eq_exp y]
        dsimp [case99StateMap, case99Step, T2_log]
        congr 2 <;> ring
      rw [hEq]
      let wm := Gm u
      have hwm_exp : (fun k => Real.exp (wm k)) = (case99StateMap g b)^[m] z0 := hGm_eq_exp u
      have hN_pos : 0 < 0 + 1 * Real.exp (wm 0) + g * Real.exp (wm 1) + 0 * Real.exp (wm 2) := by
        positivity
      have hD_pos : 0 < 0 + 1 * Real.exp (wm 0) + 0 * Real.exp (wm 1) + b * Real.exp (wm 2) := by
        positivity
      have hdN := (hasFDerivAt_affine_exp 0 ![1, g, 0] wm).log hN_pos.ne'
      have hdD := (hasFDerivAt_affine_exp 0 ![1, 0, b] wm).log hD_pos.ne'
      have hT2_eq : T2_log = fun w =>
          Real.log (0 + 1 * Real.exp (w 0) + g * Real.exp (w 1) + 0 * Real.exp (w 2)) -
          Real.log (0 + 1 * Real.exp (w 0) + 0 * Real.exp (w 1) + b * Real.exp (w 2)) := by
        ext w
        exact Real.log_div (by positivity) (by positivity)
      have hdT2 : HasFDerivAt T2_log
          (rowCLM (case99LogJacRow g b ((case99StateMap g b)^[m] z0))) wm := by
        rw [hT2_eq]
        refine (hdN.sub hdD).congr_fderiv ?_
        ext h
        have hw0 : Real.exp (wm 0) = ((case99StateMap g b)^[m] z0) 0 := congrFun hwm_exp 0
        have hw1 : Real.exp (wm 1) = ((case99StateMap g b)^[m] z0) 1 := congrFun hwm_exp 1
        have hw2 : Real.exp (wm 2) = ((case99StateMap g b)^[m] z0) 2 := congrFun hwm_exp 2
        simp [rowCLM_apply, Fin.sum_univ_three, case99LogJacRow, hw0, hw1, hw2, div_eq_inv_mul]
        ring
      have hcomp := hdT2.comp u hGm_pi
      refine hcomp.congr_fderiv ?_
      ext h
      simp [J, case99LogJacMat, Jm, rowCLM_apply, Fin.sum_univ_three]
      ring

theorem fderiv_case99_log_iterate_single {g b : ℝ}
    (hg : 0 < g) (hb : 0 < b) (m : ℕ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    (fderiv ℝ
      (fun y : Fin 3 → ℝ => Real.log (((case99StateMap g b)^[m] (fun k => Real.exp (y k))) i)) u)
      (Pi.single j 1) =
    case99LogJacMat g b m (fun k => Real.exp (u k)) i j := by
  rw [(hasFDerivAt_case99_log_iterate hg hb m u i).fderiv, rowCLM_single]

/-! ## 4. Integer-Scaled (`S = 10^6`) Outward Interval Tightening & Log-Jacobian Certifiers -/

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
      have t2 : ((BI.1 : ℝ) + (ivScale : ℝ) * u) * (hi : ℝ) ≤
          (ivScale : ℝ) * (B + u) * (hi : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hB.1]) hhi_nn
      linarith
    have hstep' := le_of_mul_le_mul_left (by linarith :
      (ivScale : ℝ) * ((ivScale : ℝ) * (A + u)) ≤ (ivScale : ℝ) * ((hi : ℝ) * (B + u))) hS
    change (ivScale : ℝ) * ((A + u) / (B + u)) ≤ (hi : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ hBu_pos]
    exact hstep'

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

/-! ### State-Only Multi-Step Tail-Box Tightener Over `ℚ` -/

def ivStateStep (gI bI : Iv) (zI : Fin 3 → Iv) : Option (Fin 3 → Iv) :=
  let uI := zI 0
  let vI := zI 1
  let wI := zI 2
  let gvI := ivMul gI vI
  let bwI := ivMul bI wI
  if 0 < uI.1 ∧ 0 ≤ gvI.1 ∧ 0 ≤ bwI.1 then
    some ![vI, wI, ivFracLin gvI bwI uI]
  else
    none

def ivStateIter (gI bI : Iv) : ℕ → (Fin 3 → Iv) → Option (Fin 3 → Iv)
  | 0, zI₀ => some zI₀
  | m + 1, zI₀ =>
      match ivStateIter gI bI m zI₀ with
      | none => none
      | some zI => ivStateStep gI bI zI

theorem ivStateIter_sound {gI bI : Iv} {g b : ℝ}
    (hg : inIv gI g) (hb : inIv bI b) :
    ∀ (m : ℕ) (zI₀ : Fin 3 → Iv) (z₀ : Fin 3 → ℝ) (zI_m : Fin 3 → Iv),
      (∀ i, inIv (zI₀ i) (z₀ i)) →
      ivStateIter gI bI m zI₀ = some zI_m →
      ∀ i, inIv (zI_m i) (((case99StateMap g b)^[m] z₀) i)
  | 0, zI₀, z₀, zI_m, hz₀, hiter => by
      simp only [ivStateIter, Option.some.injEq] at hiter
      subst hiter
      exact hz₀
  | m + 1, zI₀, z₀, zI_m, hz₀, hiter => by
      simp only [ivStateIter] at hiter
      cases hm_eq : ivStateIter gI bI m zI₀ with
      | none => rw [hm_eq] at hiter; simp at hiter
      | some zIm =>
        rw [hm_eq] at hiter
        have hz_m := ivStateIter_sound hg hb m zI₀ z₀ zIm hz₀ hm_eq
        dsimp only [ivStateStep] at hiter
        split_ifs at hiter with hguard
        simp only [Option.some.injEq] at hiter
        subst hiter
        rcases hguard with ⟨hu0, hgv0, hbw0⟩
        let zm := (case99StateMap g b)^[m] z₀
        have huI : inIv (zIm 0) (zm 0) := hz_m 0
        have hvI : inIv (zIm 1) (zm 1) := hz_m 1
        have hwI : inIv (zIm 2) (zm 2) := hz_m 2
        have hgvI : inIv (ivMul gI (zIm 1)) (g * zm 1) := inIv_mul hg hvI
        have hbwI : inIv (ivMul bI (zIm 2)) (b * zm 2) := inIv_mul hb hwI
        have hnxt : inIv (ivFracLin (ivMul gI (zIm 1)) (ivMul bI (zIm 2)) (zIm 0))
            (case99Step g b (zm 0) (zm 1) (zm 2)) := by
          simpa [case99Step] using inIv_fracLin hgv0 hbw0 hu0 hgvI hbwI huI
        intro i
        rw [Function.iterate_succ_apply']
        fin_cases i
        · exact hvI
        · exact hwI
        · exact hnxt

def checkCellTighten (gI bI : Iv) (m : ℕ) (L' U' : ℚ) (zI₀ : Fin 3 → Iv) : Bool :=
  match ivStateIter gI bI m zI₀ with
  | none => false
  | some zIm =>
      decide (L' ≤ ((zIm 2).1 : ℚ) / (ivScale : ℚ) ∧
        ((zIm 2).2 : ℚ) / (ivScale : ℚ) ≤ U')

def checkBoxTightenStep (g b L U L' U' : ℚ) (G m : ℕ) : Bool :=
  let gI := ratToIv g
  let bI := ratToIv b
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  decide (0 < L ∧ L ≤ L' ∧ L' < U' ∧ U' ≤ U ∧ 1 ≤ G) &&
  (List.finRange G).all fun i =>
    (List.finRange G).all fun j =>
      (List.finRange G).all fun k =>
        checkCellTighten gI bI m L' U'
          ![gridSubIv LN UN G i, gridSubIv LN UN G j, gridSubIv LN UN G k]

theorem box_tighten_step_sound {g b L U L' U' : ℚ} {G m : ℕ}
    (hchk : checkBoxTightenStep g b L U L' U' G m = true)
    {y : ℕ → ℝ} (hy : IsPositiveCase99Orbit (g : ℝ) (b : ℝ) y)
    {N : ℕ} (hbox : ∀ n ≥ N, (L : ℝ) ≤ y n ∧ y n ≤ (U : ℝ)) :
    ∀ n ≥ N + m + 2, (L' : ℝ) ≤ y n ∧ y n ≤ (U' : ℝ) := by
  unfold checkBoxTightenStep at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
  rcases hchk with ⟨hmeta_dec, hcells⟩
  obtain ⟨_hL, hLL', hl'u', hU'U, hG⟩ := of_decide_eq_true hmeta_dec
  have hLU : L ≤ U := hLL'.trans (hl'u'.le.trans hU'U)
  intro n hn
  let k := n - (m + 2)
  have hk_ge : N ≤ k := by omega
  have hn_eq : n = k + m + 2 := by omega
  let z₀ : Fin 3 → ℝ := ![y k, y (k + 1), y (k + 2)]
  obtain ⟨i0, hi0⟩ := exists_gridSubIv_mem hLU hG (hbox k hk_ge).1 (hbox k hk_ge).2
  obtain ⟨j0, hj0⟩ := exists_gridSubIv_mem hLU hG (hbox (k + 1) (by omega)).1 (hbox (k + 1) (by omega)).2
  obtain ⟨k0, hk0⟩ := exists_gridSubIv_mem hLU hG (hbox (k + 2) (by omega)).1 (hbox (k + 2) (by omega)).2
  have hcell := hcells i0 j0 k0
  unfold checkCellTighten at hcell
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  let zI₀ : Fin 3 → Iv := ![gridSubIv LN UN G i0, gridSubIv LN UN G j0, gridSubIv LN UN G k0]
  cases hiter : ivStateIter (ratToIv g) (ratToIv b) m zI₀ with
  | none =>
    change (match ivStateIter (ratToIv g) (ratToIv b) m zI₀ with
      | none => false
      | some zIm => _) = true at hcell
    rw [hiter] at hcell; simp at hcell
  | some zIm =>
    change (match ivStateIter (ratToIv g) (ratToIv b) m zI₀ with
      | none => false
      | some zIm => _) = true at hcell
    rw [hiter] at hcell
    obtain ⟨hloQ, hhiQ⟩ := of_decide_eq_true hcell
    have hzI₀_mem : ∀ r : Fin 3, inIv (zI₀ r) (z₀ r) := by
      intro r; fin_cases r
      · exact hi0
      · exact hj0
      · exact hk0
    have hzIm := ivStateIter_sound (inIv_ratToIv g) (inIv_ratToIv b) m zI₀ z₀ zIm hzI₀_mem hiter 2
    have horb_m : ((case99StateMap (g : ℝ) (b : ℝ))^[m] z₀) 2 = y n := by
      let yshift : ℕ → ℝ := fun r => y (k + r)
      have hyshift : IsPositiveCase99Orbit (g : ℝ) (b : ℝ) yshift :=
        ⟨fun r => hy.1 (k + r), fun r => by
          dsimp [yshift]; rw [show k + (r + 3) = (k + r) + 3 by omega, hy.2 (k + r)]; rfl⟩
      have hit := congrFun (case99StateMap_orbit_iterate hyshift m) 2
      simpa [yshift, z₀, hn_eq, Nat.add_assoc] using hit
    rw [horb_m] at hzIm
    have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have hloR : (L' : ℝ) ≤ ((zIm 2).1 : ℝ) / (ivScale : ℝ) := by exact_mod_cast hloQ
    have hhiR : ((zIm 2).2 : ℝ) / (ivScale : ℝ) ≤ (U' : ℝ) := by exact_mod_cast hhiQ
    constructor
    · exact hloR.trans ((div_le_iff₀' hS_pos).mpr hzIm.1)
    · exact ((le_div_iff₀' hS_pos).mpr hzIm.2).trans hhiR

def checkBoxTightenChain (g b : ℚ) (G m : ℕ) : List (ℚ × ℚ) → Bool
  | [] => false
  | [_] => true
  | (L, U) :: (L', U') :: rest =>
      checkBoxTightenStep g b L U L' U' G m && checkBoxTightenChain g b G m ((L', U') :: rest)

theorem box_tighten_chain_sound {g b : ℚ} {G m : ℕ} :
    ∀ (stages : List (ℚ × ℚ)) (L₀ U₀ L_f U_f : ℚ),
      stages.head? = some (L₀, U₀) →
      stages.getLast? = some (L_f, U_f) →
      checkBoxTightenChain g b G m stages = true →
      ∀ {y : ℕ → ℝ}, IsPositiveCase99Orbit (g : ℝ) (b : ℝ) y →
      (∃ N, ∀ n ≥ N, (L₀ : ℝ) ≤ y n ∧ y n ≤ (U₀ : ℝ)) →
      ∃ N', ∀ n ≥ N', (L_f : ℝ) ≤ y n ∧ y n ≤ (U_f : ℝ)
  | [], _, _, _, _, hhead, _, _, _, _, _ => by simp at hhead
  | [(L, U)], L₀, U₀, L_f, U_f, hhead, hlast, _, _, _, hbox => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
      rcases hhead with ⟨rfl, rfl⟩
      rcases hlast with ⟨rfl, rfl⟩
      exact hbox
  | (L, U) :: (L', U') :: rest, L₀, U₀, L_f, U_f, hhead, hlast, hchk, y, hy, ⟨N, hN⟩ => by
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      simp only [checkBoxTightenChain, Bool.and_eq_true] at hchk
      have hnext := box_tighten_step_sound hchk.1 hy hN
      have hlast' : ((L', U') :: rest).getLast? = some (L_f, U_f) := by simpa using hlast
      exact box_tighten_chain_sound ((L', U') :: rest) L' U' L_f U_f rfl hlast' hchk.2 hy
        ⟨N + m + 2, hnext⟩

/-! ### Simultaneous State + Log-Jacobian Interval Propagator Over `ℚ` -/

def ivStateJacStep (gI bI : Iv)
    (st : (Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :
    Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv)) :=
  let zI := st.1
  let JI := st.2
  let uI := zI 0
  let vI := zI 1
  let wI := zI 2
  let gvI := ivMul gI vI
  let bwI := ivMul bI wI
  if 0 < uI.1 ∧ 0 ≤ gvI.1 ∧ 0 ≤ bwI.1 then
    let p0 := ivRatioSelf uI gvI
    let q0 := ivRatioSelf uI bwI
    let r0 := ivSub p0 q0
    let r1 := ivRatioSelf gvI uI
    let r2 := ivNeg (ivRatioSelf bwI uI)
    let nrow : Fin 3 → Iv := fun c =>
      ivAdd (ivAdd (ivMul r0 (JI 0 c)) (ivMul r1 (JI 1 c))) (ivMul r2 (JI 2 c))
    let nxtZ : Iv := ivFracLin gvI bwI uI
    some (![vI, wI, nxtZ], ![JI 1, JI 2, nrow])
  else
    none

def ivStateJacIter (gI bI : Iv) :
    ℕ → (Fin 3 → Iv) → Option ((Fin 3 → Iv) × (Fin 3 → Fin 3 → Iv))
  | 0, zI₀ =>
      let idJ : Fin 3 → Fin 3 → Iv := fun r c => if r = c then (ivScale, ivScale) else (0, 0)
      some (zI₀, idJ)
  | m + 1, zI₀ =>
      match ivStateJacIter gI bI m zI₀ with
      | none => none
      | some st => ivStateJacStep gI bI st

theorem ivStateJacIter_sound {gI bI : Iv} {g b : ℝ}
    (hg : inIv gI g) (hb : inIv bI b) :
    ∀ (m : ℕ) (zI₀ : Fin 3 → Iv) (z₀ : Fin 3 → ℝ) (zI_m : Fin 3 → Iv) (JI_m : Fin 3 → Fin 3 → Iv),
      (∀ i, inIv (zI₀ i) (z₀ i)) →
      ivStateJacIter gI bI m zI₀ = some (zI_m, JI_m) →
      (∀ i, inIv (zI_m i) (((case99StateMap g b)^[m] z₀) i)) ∧
      (∀ i j, inIv (JI_m i j) (case99LogJacMat g b m z₀ i j))
  | 0, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter, Option.some.injEq, Prod.mk.injEq] at hiter
      rcases hiter with ⟨rfl, rfl⟩
      refine ⟨hz₀, fun i j => ?_⟩
      by_cases hij : i = j <;> simp [hij, case99LogJacMat, inIv]
  | m + 1, zI₀, z₀, zI_m, JI_m, hz₀, hiter => by
      simp only [ivStateJacIter] at hiter
      cases hm_eq : ivStateJacIter gI bI m zI₀ with
      | none => rw [hm_eq] at hiter; simp at hiter
      | some st =>
        rw [hm_eq] at hiter
        obtain ⟨hz_m, hJ_m⟩ := ivStateJacIter_sound hg hb m zI₀ z₀ st.1 st.2 hz₀ hm_eq
        dsimp only [ivStateJacStep] at hiter
        split_ifs at hiter with hguard
        simp only [Option.some.injEq, Prod.mk.injEq] at hiter
        rcases hiter with ⟨rfl, rfl⟩
        rcases hguard with ⟨hu0, hgv0, hbw0⟩
        let zm := (case99StateMap g b)^[m] z₀
        have huI : inIv (st.1 0) (zm 0) := hz_m 0
        have hvI : inIv (st.1 1) (zm 1) := hz_m 1
        have hwI : inIv (st.1 2) (zm 2) := hz_m 2
        have hgvI : inIv (ivMul gI (st.1 1)) (g * zm 1) := inIv_mul hg hvI
        have hbwI : inIv (ivMul bI (st.1 2)) (b * zm 2) := inIv_mul hb hwI
        have hp0 : inIv (ivRatioSelf (st.1 0) (ivMul gI (st.1 1)))
            (zm 0 / (g * zm 1 + zm 0)) :=
          inIv_ratioSelf hu0.le hgv0 (by omega) huI hgvI
        have hq0 : inIv (ivRatioSelf (st.1 0) (ivMul bI (st.1 2)))
            (zm 0 / (b * zm 2 + zm 0)) :=
          inIv_ratioSelf hu0.le hbw0 (by omega) huI hbwI
        have hr0 : inIv (ivSub (ivRatioSelf (st.1 0) (ivMul gI (st.1 1)))
            (ivRatioSelf (st.1 0) (ivMul bI (st.1 2))))
            (case99LogJacRow g b zm 0) := by
          simpa [case99LogJacRow] using inIv_sub hp0 hq0
        have hr1 : inIv (ivRatioSelf (ivMul gI (st.1 1)) (st.1 0))
            (case99LogJacRow g b zm 1) := by
          have hp1 := inIv_ratioSelf hgv0 hu0.le (by omega) hgvI huI
          have hEqNum : zm 0 + g * zm 1 = g * zm 1 + zm 0 := add_comm _ _
          rw [hEqNum] at hp1
          simpa [case99LogJacRow] using hp1
        have hr2 : inIv (ivNeg (ivRatioSelf (ivMul bI (st.1 2)) (st.1 0)))
            (case99LogJacRow g b zm 2) := by
          have hq2 := inIv_ratioSelf hbw0 hu0.le (by omega) hbwI huI
          have hEqDen : zm 0 + b * zm 2 = b * zm 2 + zm 0 := add_comm _ _
          rw [hEqDen] at hq2
          simpa [case99LogJacRow] using inIv_neg hq2
        have hnxtZ : inIv (ivFracLin (ivMul gI (st.1 1)) (ivMul bI (st.1 2)) (st.1 0))
            (case99Step g b (zm 0) (zm 1) (zm 2)) := by
          simpa [case99Step] using inIv_fracLin hgv0 hbw0 hu0 hgvI hbwI huI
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
          · dsimp [case99LogJacMat]
            exact inIv_add (inIv_add (inIv_mul hr0 (hJ_m 0 c)) (inIv_mul hr1 (hJ_m 1 c)))
              (inIv_mul hr2 (hJ_m 2 c))

def checkCellContraction (gI bI : Iv) (m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ)
    (zI₀ : Fin 3 → Iv) : Bool :=
  match ivStateJacIter gI bI m zI₀ with
  | none => false
  | some (_, JI) =>
      decide (∀ r : Fin 3,
        (((ivAbsHi (JI r 0) * w 0 + ivAbsHi (JI r 1) * w 1 + ivAbsHi (JI r 2) * w 2 : ℤ) : ℚ) /
          ((ivScale * w r : ℤ) : ℚ)) ≤ κ)

def checkLogJacobianGrid (g b L U : ℚ) (G m : ℕ) (w : Fin 3 → ℤ) (κ : ℚ) : Bool :=
  let gI := ratToIv g
  let bI := ratToIv b
  let LN := (ivScale * L.num) / (L.den : ℤ)
  let UN := cdivZ (ivScale * U.num) (U.den : ℤ)
  decide (1 ≤ G ∧ 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2) &&
  (List.finRange G).all fun i =>
    (List.finRange G).all fun j =>
      (List.finRange G).all fun k =>
        checkCellContraction gI bI m w κ
          ![gridSubIv LN UN G i, gridSubIv LN UN G j, gridSubIv LN UN G k]

theorem log_jacobian_grid_sound {g b L U : ℚ} {G m : ℕ} {w : Fin 3 → ℤ} {κ : ℚ}
    (hg : 0 < g) (hb : 0 < b) (hL : 0 < L) (hLU : L ≤ U)
    (hchk : checkLogJacobianGrid g b L U G m w κ = true) :
    ∀ u : Fin 3 → ℝ, (∀ i, Real.log (L : ℝ) ≤ u i ∧ u i ≤ Real.log (U : ℝ)) →
    ∀ i : Fin 3,
      (∑ j : Fin 3,
        |(fderiv ℝ
          (fun y : Fin 3 → ℝ =>
            Real.log (((case99StateMap (g : ℝ) (b : ℝ))^[m]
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
  cases hiter : ivStateJacIter (ratToIv g) (ratToIv b) m zI₀ with
  | none =>
    change (match ivStateJacIter (ratToIv g) (ratToIv b) m zI₀ with
      | none => false
      | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell; simp at hcell
  | some st =>
    change (match ivStateJacIter (ratToIv g) (ratToIv b) m zI₀ with
      | none => false
      | some (_, JI) => _) = true at hcell
    rw [hiter] at hcell
    have hrowQ := (of_decide_eq_true hcell) i
    have hzI₀_mem : ∀ r : Fin 3, inIv (zI₀ r) (z₀ r) := by
      intro r; fin_cases r
      · exact hi0
      · exact hj0
      · exact hk0
    obtain ⟨_, hJI_mem⟩ := ivStateJacIter_sound (inIv_ratToIv g) (inIv_ratToIv b)
      m zI₀ z₀ st.1 st.2 hzI₀_mem hiter
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hfderiv_eq : ∀ j : Fin 3,
        (fderiv ℝ (fun y : Fin 3 → ℝ =>
          Real.log (((case99StateMap (g : ℝ) (b : ℝ))^[m]
            (fun k => Real.exp (y k))) i)) u) (Pi.single j 1) =
        case99LogJacMat (g : ℝ) (b : ℝ) m z₀ i j :=
      fun j => fderiv_case99_log_iterate_single hgR hbR m u i j
    have hS_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have habs0 := inIv_abs_le (hJI_mem i 0)
    have habs1 := inIv_abs_le (hJI_mem i 1)
    have habs2 := inIv_abs_le (hJI_mem i 2)
    have hw0_nn : (0 : ℝ) ≤ (w 0 : ℝ) := (hw_pos 0).le
    have hw1_nn : (0 : ℝ) ≤ (w 1 : ℝ) := (hw_pos 1).le
    have hw2_nn : (0 : ℝ) ≤ (w 2 : ℝ) := (hw_pos 2).le
    have hsum_le : (ivScale : ℝ) *
        (∑ j : Fin 3, |case99LogJacMat (g : ℝ) (b : ℝ) m z₀ i j| * (w j : ℝ)) ≤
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
      (∑ j : Fin 3, |case99LogJacMat (g : ℝ) (b : ℝ) m z₀ i j| * (w j : ℝ)) / (w i : ℝ)
        = ((ivScale : ℝ) *
            (∑ j : Fin 3, |case99LogJacMat (g : ℝ) (b : ℝ) m z₀ i j| * (w j : ℝ))) /
            ((ivScale : ℝ) * (w i : ℝ)) := by
            rw [mul_div_mul_left _ _ hS_pos.ne']
      _ ≤ ((ivAbsHi (st.2 i 0) : ℝ) * (w 0 : ℝ) +
            (ivAbsHi (st.2 i 1) : ℝ) * (w 1 : ℝ) +
            (ivAbsHi (st.2 i 2) : ℝ) * (w 2 : ℝ)) /
            ((ivScale : ℝ) * (w i : ℝ)) :=
            div_le_div_of_nonneg_right hsum_le (mul_pos hS_pos (hw_pos i)).le
      _ ≤ (κ : ℝ) := hrowR

/-! ## 5. Master Certificate Wrapper & Certified Global / Local Benchmarks -/

/-- Master theorem turning a verified asymptotic ceiling + rational box-tightening chain +
weighted `D(T^m)_log` grid contraction check into unconditional global asymptotic stability
with explicit geometric convergence rate `κ^{1/m}` for Equation #99. -/
theorem certified_case99_global_gas
    (g b m₀ U₀ L_f U_f κ : ℚ) (stages : List (ℚ × ℚ)) (G_t m_t G_j m_j : ℕ) (w : Fin 3 → ℤ)
    (hg : 0 < g) (hg1 : g < 1) (hb : 0 < b)
    (hm₀_pos : 0 < m₀)
    (hm₀_lt : (m₀ : ℝ) < mExact (g : ℝ) (b : ℝ))
    (hbm : (g : ℝ) < ((b : ℝ) + 1) * (m₀ : ℝ))
    (hU₀ : (m₀ : ℝ) / (((b : ℝ) + 1) * (m₀ : ℝ) - (g : ℝ)) < (U₀ : ℝ))
    (hL_f_pos : 0 < L_f)
    (h_eq_in : (L_f : ℝ) < case99Equilibrium (g : ℝ) (b : ℝ) ∧
      case99Equilibrium (g : ℝ) (b : ℝ) < (U_f : ℝ))
    (hm_j : 1 ≤ m_j)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hw_pos : ∀ i, 0 < w i)
    (hhead : stages.head? = some (m₀, U₀))
    (hlast : stages.getLast? = some (L_f, U_f))
    (hchain : checkBoxTightenChain g b G_t m_t stages = true)
    (hgrid : checkLogJacobianGrid g b L_f U_f G_j m_j w κ = true) :
    let ybar := case99Equilibrium (g : ℝ) (b : ℝ)
    (∀ c : ℝ, 0 < c →
      (c = ((g : ℝ) * c + c) / ((b : ℝ) * c + c) ↔ c = ybar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit (g : ℝ) (b : ℝ) y →
      |y 0 - ybar| < δ → |y 1 - ybar| < δ → |y 2 - ybar| < δ → ∀ n, |y n - ybar| < ε) ∧
    (∀ y : ℕ → ℝ, IsPositiveCase99Orbit (g : ℝ) (b : ℝ) y →
      Tendsto y atTop (𝓝 ybar) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |y n - ybar| ≤ C₀ * ((κ : ℝ) ^ ((1 : ℝ) / (m_j : ℝ))) ^ n) := by
  intro ybar
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hg1R : (g : ℝ) < 1 := by exact_mod_cast hg1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hm₀R_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
  have hL_fR : (0 : ℝ) < (L_f : ℝ) := by exact_mod_cast hL_f_pos
  have hLU_f : L_f ≤ U_f := by
    have : (L_f : ℝ) < (U_f : ℝ) := lt_trans h_eq_in.1 h_eq_in.2
    exact_mod_cast this.le
  have habsorb_state : ∀ z₀ : Fin 3 → ℝ, (∀ i, 0 < z₀ i) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i : Fin 3,
        (L_f : ℝ) ≤ ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) i ∧
        ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) i ≤ (U_f : ℝ) := by
    intro z₀ hz₀
    let yseq : ℕ → ℝ := fun n => ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 0
    have hyseq_iter : ∀ n : ℕ,
        (case99StateMap (g : ℝ) (b : ℝ))^[n] z₀ = ![yseq n, yseq (n + 1), yseq (n + 2)] := by
      intro n
      have h1 : yseq (n + 1) = ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 1 := by
        show ((case99StateMap (g : ℝ) (b : ℝ))^[n + 1] z₀) 0 =
          ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 1
        rw [Function.iterate_succ_apply']; rfl
      have h2 : yseq (n + 2) = ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 2 := by
        show ((case99StateMap (g : ℝ) (b : ℝ))^[(n + 1) + 1] z₀) 0 =
          ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
      ext i; fin_cases i
      · rfl
      · exact h1.symm
      · exact h2.symm
    have hy_orbit : IsPositiveCase99Orbit (g : ℝ) (b : ℝ) yseq := by
      refine ⟨fun n => iterate_pos_octant (case99StateMap_pos hgR hbR) n z₀ hz₀ 0, fun n => ?_⟩
      have h3 : yseq (n + 3) = ((case99StateMap (g : ℝ) (b : ℝ))^[n + 1] z₀) 2 := by
        have := congrFun (hyseq_iter (n + 1)) 2
        simpa [Nat.add_assoc] using this.symm
      rw [h3, Function.iterate_succ_apply', hyseq_iter n]
      rfl
    obtain ⟨N_lo, hN_lo⟩ := eventual_lower_bound_mExact hgR hg1R hbR hy_orbit hm₀_lt
    obtain ⟨N_hi, hN_hi⟩ := eventual_upper_bound_direct hgR hg1R hbR hy_orbit hm₀R_pos hm₀_lt hbm hU₀
    have hinit_box : ∃ N, ∀ n ≥ N, (m₀ : ℝ) ≤ yseq n ∧ yseq n ≤ (U₀ : ℝ) :=
      ⟨max N_lo N_hi, fun n hn =>
        ⟨hN_lo n ((le_max_left _ _).trans hn), hN_hi n ((le_max_right _ _).trans hn)⟩⟩
    obtain ⟨N', hN'⟩ := box_tighten_chain_sound stages m₀ U₀ L_f U_f hhead hlast hchain hy_orbit hinit_box
    refine ⟨N', fun n hn i => ?_⟩
    rw [hyseq_iter n]
    fin_cases i
    · exact hN' n hn
    · exact hN' (n + 1) (by omega)
    · exact hN' (n + 2) (by omega)
  have hjac := log_jacobian_grid_sound hg hb hL_f_pos hLU_f hgrid
  have hwR : ∀ i : Fin 3, (0 : ℝ) < (w i : ℝ) := fun i => by exact_mod_cast hw_pos i
  have hκ0R : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ0
  have hκ1R : (κ : ℝ) < 1 := by exact_mod_cast hκ1
  obtain ⟨hglobal, hlyap⟩ := eventual_log_box_jacobian_gas
    (T := case99StateMap (g : ℝ) (b : ℝ))
    (xbar := ybar) (L := (L_f : ℝ)) (U := (U_f : ℝ)) (κ := (κ : ℝ)) (m := m_j)
    (w := fun i => (w i : ℝ))
    hL_fR h_eq_in.1 h_eq_in.2 hm_j hκ0R hκ1R hwR
    (case99StateMap_pos hgR hbR)
    (case99StateMap_contDiffOn hbR)
    (case99StateMap_fixed hgR hbR)
    habsorb_state hjac
  refine ⟨fun c hc => case99Equilibrium_iff hgR hbR c hc, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨δ, hδ_pos, fun y hy_orb d0 d1 d2 n => ?_⟩
    let z₀ : Fin 3 → ℝ := ![y 0, y 1, y 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> exact hy_orb.1 _
    have hz₀_close : ∀ i, |z₀ i - ybar| < δ := by
      intro i; fin_cases i
      · exact d0
      · exact d1
      · exact d2
    have hout := hδ z₀ hz₀_pos hz₀_close n 0
    rw [case99StateMap_orbit_iterate hy_orb n] at hout
    exact hout
  · intro y hy_orb
    let z₀ : Fin 3 → ℝ := ![y 0, y 1, y 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> exact hy_orb.1 _
    obtain ⟨htend, C₀, hC₀, N₁, hrate⟩ := hglobal z₀ hz₀_pos
    refine ⟨?_, C₀, hC₀, N₁, fun n hn => ?_⟩
    · have h0 := (tendsto_pi_nhds.mp htend) 0
      have hEqSeq : (fun n => ((case99StateMap (g : ℝ) (b : ℝ))^[n] z₀) 0) = y := by
        ext n; rw [case99StateMap_orbit_iterate hy_orb n]; rfl
      rwa [hEqSeq] at h0
    · have hb_n := hrate n hn 0
      rw [case99StateMap_orbit_iterate hy_orb n] at hb_n
      simpa using hb_n

/-! ### 5.1 Spurious Saddle Boundary `(g, b) = (1/4, 1/2)` (`m_exact = 1/4 = g`, `ȳ = 5/6`) -/

def saddle14Stages : List (ℚ × ℚ) := [(249 / 1000, 101 / 50), (3 / 5, 1)]

theorem saddle14_chain_ok :
    checkBoxTightenChain (1 / 4) (1 / 2) 4 6 saddle14Stages = true := by decide +kernel

theorem saddle14_grid_ok :
    checkLogJacobianGrid (1 / 4) (1 / 2) (3 / 5) 1 4 6 ![10, 5, 4] (1 / 5) = true := by
  decide +kernel

theorem mExact_at_1div4_1div2 :
    mExact (1 / 4 : ℝ) (1 / 2 : ℝ) = 1 / 4 := by
  unfold mExact rParam sStar thetaParam
  norm_num

/-- **Unconditional Global Asymptotic Stability at `(g, b) = (1/4, 1/2)`:**
At `(g, b) = (1/4, 1/2)`, `m_exact(1/4, 1/2) = 1/4 = g` meets the spurious one-step `M–m` saddle
`[1/4, 2]`, yet `ȳ = 5/6` is globally asymptotically stable with asymptotic geometric rate
`(1/5)^{1/6}`. -/
theorem saddle_point_1div4_1div2_gas :
    mExact (1 / 4 : ℝ) (1 / 2 : ℝ) = 1 / 4 ∧
    (∀ c : ℝ, 0 < c → (c = ((1 / 4 : ℝ) * c + c) / ((1 / 2 : ℝ) * c + c) ↔ c = 5 / 6)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit (1 / 4) (1 / 2) y →
      |y 0 - 5 / 6| < δ → |y 1 - 5 / 6| < δ → |y 2 - 5 / 6| < δ → ∀ n, |y n - 5 / 6| < ε) ∧
    (∀ y : ℕ → ℝ, IsPositiveCase99Orbit (1 / 4) (1 / 2) y →
      Tendsto y atTop (𝓝 (5 / 6 : ℝ)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |y n - 5 / 6| ≤ C₀ * (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ n) := by
  have heq_val : case99Equilibrium ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) = (5 / 6 : ℝ) := by
    unfold case99Equilibrium; norm_num
  have h := certified_case99_global_gas (1 / 4) (1 / 2) (249 / 1000) (101 / 50) (3 / 5) 1 (1 / 5)
    saddle14Stages 4 6 4 6 ![10, 5, 4]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show ((1 / 4 : ℚ) : ℝ) = 1 / 4 by norm_num,
          show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num, mExact_at_1div4_1div2]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [heq_val]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl saddle14_chain_ok saddle14_grid_ok
  refine ⟨mExact_at_1div4_1div2, ?_⟩
  dsimp only at h
  rw [heq_val,
    show ((1 / 4 : ℚ) : ℝ) = 1 / 4 by norm_num,
    show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num,
    show ((1 / 5 : ℚ) : ℝ) = 1 / 5 by norm_num,
    show ((6 : ℕ) : ℝ) = 6 by norm_num] at h
  exact h

/-! ### 5.2 Strictly Beyond `m_exact = g` at `(g, b) = (2/5, 3/4)` (`m_exact = 64/225 < 2/5`, `ȳ = 4/5`) -/

def beyond25Stages : List (ℚ × ℚ) := [
  (7 / 25, 16 / 5), (17 / 50, 47 / 20), (53 / 100, 139 / 100), (71 / 100, 89 / 100)
]

theorem beyond25_chain_ok :
    checkBoxTightenChain (2 / 5) (3 / 4) 5 6 beyond25Stages = true := by decide +kernel

theorem beyond25_grid_ok :
    checkLogJacobianGrid (2 / 5) (3 / 4) (71 / 100) (89 / 100) 5 6 ![10, 6, 5] (1 / 5) = true := by
  decide +kernel

theorem mExact_at_2div5_3div4 :
    mExact (2 / 5 : ℝ) (3 / 4 : ℝ) = 64 / 225 := by
  unfold mExact rParam sStar thetaParam
  norm_num

/-- **Unconditional Global Asymptotic Stability Strictly Below `m_exact = g` at `(g, b) = (2/5, 3/4)`:**
At `(g, b) = (2/5, 3/4)`, `m_exact(2/5, 3/4) = 64/225 < 2/5 = g` lies strictly below the spurious
one-step `M–m` saddle `[2/5, 4/3]` (so one-step `M–m` iteration stalls at `[2/5, 4/3]`), yet three
`T^6` tightening stages break past the saddle and certify unconditional global asymptotic stability
of `ȳ = 4/5` at rate `(1/5)^{1/6}`. -/
theorem beyond_saddle_2div5_3div4_gas :
    mExact (2 / 5 : ℝ) (3 / 4 : ℝ) = 64 / 225 ∧
    (64 / 225 : ℝ) < 2 / 5 ∧
    (∀ c : ℝ, 0 < c → (c = ((2 / 5 : ℝ) * c + c) / ((3 / 4 : ℝ) * c + c) ↔ c = 4 / 5)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit (2 / 5) (3 / 4) y →
      |y 0 - 4 / 5| < δ → |y 1 - 4 / 5| < δ → |y 2 - 4 / 5| < δ → ∀ n, |y n - 4 / 5| < ε) ∧
    (∀ y : ℕ → ℝ, IsPositiveCase99Orbit (2 / 5) (3 / 4) y →
      Tendsto y atTop (𝓝 (4 / 5 : ℝ)) ∧
      ∃ C₀ ≥ 0, ∃ N₁ : ℕ, ∀ n ≥ N₁,
        |y n - 4 / 5| ≤ C₀ * (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ n) := by
  have heq_val : case99Equilibrium ((2 / 5 : ℚ) : ℝ) ((3 / 4 : ℚ) : ℝ) = (4 / 5 : ℝ) := by
    unfold case99Equilibrium; norm_num
  have h := certified_case99_global_gas (2 / 5) (3 / 4) (7 / 25) (16 / 5) (71 / 100) (89 / 100)
    (1 / 5) beyond25Stages 5 6 5 6 ![10, 6, 5]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [show ((2 / 5 : ℚ) : ℝ) = 2 / 5 by norm_num,
          show ((3 / 4 : ℚ) : ℝ) = 3 / 4 by norm_num, mExact_at_2div5_3div4]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [heq_val]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> decide)
    rfl rfl beyond25_chain_ok beyond25_grid_ok
  refine ⟨mExact_at_2div5_3div4, by norm_num, ?_⟩
  dsimp only at h
  rw [heq_val,
    show ((2 / 5 : ℚ) : ℝ) = 2 / 5 by norm_num,
    show ((3 / 4 : ℚ) : ℝ) = 3 / 4 by norm_num,
    show ((1 / 5 : ℚ) : ℝ) = 1 / 5 by norm_num,
    show ((6 : ℕ) : ℝ) = 6 by norm_num] at h
  exact h

/-! ### 5.3 Super-Threshold Thompson Basin Above `1 + √2` at `(g, b) = (1/2, 5/2)` (`ȳ = 3/7`) -/

theorem basin12_52_grid_ok :
    checkLogJacobianGrid (1 / 2) (5 / 2) (8 / 21) (27 / 56) 6 8 (fun _ => 1) (9 / 10) = true := by
  decide +kernel

/-- **Certified Positive Thompson Contraction Basin & Nonlinear Lyapunov Stability Above `1 + √2`
(`Conjecture 5.99.2` Regime `(5.99.3)`, `(g, b) = (1/2, 5/2)`):**
At `(g, b) = (1/2, 5/2)`:
1. `b = 5/2 > 1 + √2` and `case99CritCurve (5/2) < 1/2 = g`, placing `(1/2, 5/2)` strictly inside
   the above-threshold locally stable branch `(5.99.3)` of Camouzis & Ladas Conjecture 5.99.2;
2. `3/7` is the unique positive equilibrium and is nonlinearly Lyapunov stable;
3. Every positive solution initialized in the macroscopic rational cube `[8/21, 27/56]³`
   (`= [(3/7)/(9/8), (3/7)·(9/8)]³`, Thompson ball of radius `ln(9/8)`) satisfies
   `8/21 ≤ y_{8q+r} ≤ 27/56` for all `q ≥ 0` and `r ∈ {0, 1, 2}`,
   `|y_{8q+r} - 3/7| ≤ ((27/56) ln(9/8)) · (9/10)^q` (`r ∈ {0, 1, 2}`), and `y_n → 3/7` as `n → ∞`. -/
theorem super_threshold_1div2_5div2_basin :
    1 + Real.sqrt 2 < (5 / 2 : ℝ) ∧
    case99CritCurve (5 / 2) < (1 / 2 : ℝ) ∧
    (∀ c : ℝ, 0 < c → (c = ((1 / 2 : ℝ) * c + c) / ((5 / 2 : ℝ) * c + c) ↔ c = 3 / 7)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℕ → ℝ, IsPositiveCase99Orbit (1 / 2) (5 / 2) y →
      |y 0 - 3 / 7| < δ → |y 1 - 3 / 7| < δ → |y 2 - 3 / 7| < δ → ∀ n, |y n - 3 / 7| < ε) ∧
    (∀ y : ℕ → ℝ, IsPositiveCase99Orbit (1 / 2) (5 / 2) y →
      (8 / 21 : ℝ) ≤ y 0 ∧ y 0 ≤ (27 / 56 : ℝ) →
      (8 / 21 : ℝ) ≤ y 1 ∧ y 1 ≤ (27 / 56 : ℝ) →
      (8 / 21 : ℝ) ≤ y 2 ∧ y 2 ≤ (27 / 56 : ℝ) →
      (∀ q : ℕ, ∀ r < 3, (8 / 21 : ℝ) ≤ y (8 * q + r) ∧ y (8 * q + r) ≤ (27 / 56 : ℝ) ∧
        |y (8 * q + r) - 3 / 7| ≤ ((27 / 56 : ℝ) * Real.log (9 / 8)) * (9 / 10 : ℝ) ^ q) ∧
      Tendsto y atTop (𝓝 (3 / 7 : ℝ))) := by
  have hsqrt2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb_gt : 1 + Real.sqrt 2 < (5 / 2 : ℝ) := by linarith
  have hcrit_lt : case99CritCurve (5 / 2) < (1 / 2 : ℝ) := by
    unfold case99CritCurve
    have hrad : (12 : ℝ) * (5 / 2) ^ 2 + 16 * (5 / 2) + 5 = 120 := by norm_num
    rw [hrad, div_lt_iff₀ (by norm_num)]
    have hs120 : Real.sqrt 120 < (64 / 5 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have heq_val : case99Equilibrium (1 / 2 : ℝ) (5 / 2 : ℝ) = (3 / 7 : ℝ) := by
    unfold case99Equilibrium; norm_num
  have hgrid_sound := log_jacobian_grid_sound
    (g := 1 / 2) (b := 5 / 2) (L := 8 / 21) (U := 27 / 56) (G := 6) (m := 8)
    (w := fun _ => 1) (κ := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) basin12_52_grid_ok
  have hjac_unweighted : ∀ u : Fin 3 → ℝ,
      (∀ i, Real.log ((3 / 7 : ℝ) / (9 / 8 : ℝ)) ≤ u i ∧
        u i ≤ Real.log ((3 / 7 : ℝ) * (9 / 8 : ℝ))) →
      ∀ i : Fin 3,
        ∑ j : Fin 3,
          |(fderiv ℝ
            (fun y : Fin 3 → ℝ =>
              Real.log (((case99StateMap (1 / 2 : ℝ) (5 / 2 : ℝ))^[8]
                (fun k => Real.exp (y k))) i)) u)
            (Pi.single j 1)| ≤ (9 / 10 : ℝ) := by
    intro u hu i
    have hL_eq : ((3 / 7 : ℝ) / (9 / 8 : ℝ)) = ((8 / 21 : ℚ) : ℝ) := by norm_num
    have hU_eq : ((3 / 7 : ℝ) * (9 / 8 : ℝ)) = ((27 / 56 : ℚ) : ℝ) := by norm_num
    rw [hL_eq, hU_eq] at hu
    have hrow := hgrid_sound u hu i
    rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num,
        show ((5 / 2 : ℚ) : ℝ) = 5 / 2 by norm_num,
        show ((9 / 10 : ℚ) : ℝ) = 9 / 10 by norm_num] at hrow
    simp only [Int.cast_one, mul_one, div_one] at hrow
    exact hrow
  have hfix : case99StateMap (1 / 2 : ℝ) (5 / 2 : ℝ) (fun _ => (3 / 7 : ℝ)) =
      fun _ => (3 / 7 : ℝ) := by
    rw [← heq_val]
    exact case99StateMap_fixed (by norm_num) (by norm_num)
  obtain ⟨hbasin, hlyap⟩ := local_log_ball_jacobian_basin
    (T := case99StateMap (1 / 2 : ℝ) (5 / 2 : ℝ))
    (xbar := 3 / 7) (ρ := 9 / 8) (κ := 9 / 10) (m := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (case99StateMap_pos (by norm_num) (by norm_num))
    (case99StateMap_contDiffOn (by norm_num))
    hfix hjac_unweighted
  refine ⟨hb_gt, hcrit_lt, ?_, ?_, ?_⟩
  · intro c hc
    have := case99Equilibrium_iff (g := 1 / 2) (b := 5 / 2) (by norm_num) (by norm_num) c hc
    rwa [heq_val] at this
  · intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨δ, hδ_pos, fun y hy_orb d0 d1 d2 n => ?_⟩
    let z₀ : Fin 3 → ℝ := ![y 0, y 1, y 2]
    have hz₀_pos : ∀ i, 0 < z₀ i := by intro i; fin_cases i <;> exact hy_orb.1 _
    have hz₀_close : ∀ i, |z₀ i - 3 / 7| < δ := by
      intro i; fin_cases i
      · exact d0
      · exact d1
      · exact d2
    have hout := hδ z₀ hz₀_pos hz₀_close n 0
    rw [case99StateMap_orbit_iterate hy_orb n] at hout
    exact hout
  · intro y hy_orb hy0 hy1 hy2
    let z₀ : Fin 3 → ℝ := ![y 0, y 1, y 2]
    have hz₀_box : ∀ i : Fin 3,
        (3 / 7 : ℝ) / (9 / 8 : ℝ) ≤ z₀ i ∧ z₀ i ≤ (3 / 7 : ℝ) * (9 / 8 : ℝ) := by
      have hL_eq : (3 / 7 : ℝ) / (9 / 8 : ℝ) = 8 / 21 := by norm_num
      have hU_eq : (3 / 7 : ℝ) * (9 / 8 : ℝ) = 27 / 56 := by norm_num
      rw [hL_eq, hU_eq]
      intro i; fin_cases i
      · exact hy0
      · exact hy1
      · exact hy2
    obtain ⟨hinv_q, hrate_q, htend⟩ := hbasin z₀ hz₀_box
    refine ⟨fun q r hr => ?_, ?_⟩
    · have hL_eq : (3 / 7 : ℝ) / (9 / 8 : ℝ) = 8 / 21 := by norm_num
      have hU_eq : (3 / 7 : ℝ) * (9 / 8 : ℝ) = 27 / 56 := by norm_num
      have hi := hinv_q q ⟨r, hr⟩
      have hrq := hrate_q q ⟨r, hr⟩
      rw [Nat.mul_comm q 8, case99StateMap_orbit_iterate hy_orb (8 * q), hL_eq, hU_eq] at hi
      rw [Nat.mul_comm q 8, case99StateMap_orbit_iterate hy_orb (8 * q), hU_eq] at hrq
      have hcoord : (![y (8 * q), y (8 * q + 1), y (8 * q + 2)] : Fin 3 → ℝ) ⟨r, hr⟩ =
          y (8 * q + r) := by
        match r, hr with
        | 0, _ => simp
        | 1, _ => simp
        | 2, _ => simp
      rw [hcoord] at hi hrq
      exact ⟨hi.1, hi.2, hrq⟩
    · have h0 := (tendsto_pi_nhds.mp htend) 0
      have hEqSeq : (fun n => ((case99StateMap (1 / 2 : ℝ) (5 / 2 : ℝ))^[n] z₀) 0) = y := by
        ext n; rw [case99StateMap_orbit_iterate hy_orb n]; rfl
      rwa [hEqSeq] at h0

end Case99Subcritical
