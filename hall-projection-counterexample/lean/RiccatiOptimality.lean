import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
open Finset Real
namespace HallScales

/-- **Variational Optimality of `Θ(log(log d) / log d)` for Finite-Cushion Cap-Tree Recursions.**

Suppose level parameters `(K_0, ..., K_{n-1})` with `K_j ≥ 4 c_0` satisfy the tree survival
recursion `q_0 = 1`, `q_{k+1} = 2 p_{n-1-k} q_k - p_{n-1-k}^2 q_k^2` with cushion bias
`1/2 + c_0 / K_j ≤ p_j ≤ 1` (`c_0 > 0`) and dimension scaling
`c_1 ∑_{j < n} log(K_j / (2 c_0)) ≤ log d` (`c_1 > 0`). Then whenever `q_n = δ ∈ (0, 1/4]`,
one has `log d ≥ (3 c_1 / (16 δ)) log(1 / (4 δ))`. -/
theorem riccati_variational_optimality {n : ℕ} {c₀ c₁ d δ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (K p q : ℕ → ℝ)
    (hq0 : q 0 = 1)
    (hq_step : ∀ k < n, q (k + 1) = 2 * p (n - 1 - k) * q k - (p (n - 1 - k)) ^ 2 * (q k) ^ 2)
    (hK : ∀ j < n, 4 * c₀ ≤ K j)
    (hp_lo : ∀ j < n, 1 / 2 + c₀ / K j ≤ p j)
    (hp_hi : ∀ j < n, p j ≤ 1)
    (hdim : c₁ * (∑ j ∈ range n, Real.log (K j / (2 * c₀))) ≤ Real.log d)
    (hδ_eq : q n = δ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    (3 * c₁ / (16 * δ)) * Real.log (1 / (4 * δ)) ≤ Real.log d := by
  classical
  -- Step 1: `0 < q k ≤ 1` for all `k ≤ n`.
  have hq_bounds : ∀ k ≤ n, 0 < q k ∧ q k ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; rw [hq0]; norm_num
    | succ k ih =>
      intro hk
      obtain ⟨hqk_pos, hqk_le⟩ := ih (by omega)
      have hj : n - 1 - k < n := by omega
      have hKj_pos : 0 < K (n - 1 - k) := lt_of_lt_of_le (by positivity) (hK _ hj)
      have hp_pos : 0 < p (n - 1 - k) := by
        have := hp_lo _ hj
        have : 0 < c₀ / K (n - 1 - k) := div_pos hc₀ hKj_pos
        linarith
      have hp_le1 := hp_hi _ hj
      have hpq_pos : 0 < p (n - 1 - k) * q k := mul_pos hp_pos hqk_pos
      have hpq_le1 : p (n - 1 - k) * q k ≤ 1 := by
        calc p (n - 1 - k) * q k ≤ 1 * 1 := mul_le_mul hp_le1 hqk_le hqk_pos.le zero_le_one
          _ = 1 := mul_one 1
      rw [hq_step k (by omega)]
      constructor
      · nlinarith
      · have hcompl : 2 * p (n - 1 - k) * q k - p (n - 1 - k) ^ 2 * q k ^ 2 =
            1 - (1 - p (n - 1 - k) * q k) ^ 2 := by ring
        rw [hcompl]
        nlinarith [sq_nonneg (1 - p (n - 1 - k) * q k)]
  -- Step 2: Single-step lower bounds on `q (k + 1)` for `k < n`.
  let b : ℕ → ℝ := fun k => 2 * c₀ / K (n - 1 - k)
  have hb_bounds : ∀ k < n, 0 < b k ∧ b k ≤ 1 / 2 := by
    intro k hk
    have hj : n - 1 - k < n := by omega
    have hKj := hK _ hj
    have hKj_pos : 0 < K (n - 1 - k) := lt_of_lt_of_le (by positivity) hKj
    refine ⟨div_pos (by positivity) hKj_pos, ?_⟩
    rw [div_le_div_iff₀ hKj_pos (by norm_num)]
    linarith
  have hstep_fair : ∀ k < n, q k - (q k) ^ 2 / 4 ≤ q (k + 1) := by
    intro k hk
    have hj : n - 1 - k < n := by omega
    obtain ⟨hqk_pos, hqk_le⟩ := hq_bounds k (by omega)
    have hKj_pos : 0 < K (n - 1 - k) := lt_of_lt_of_le (by positivity) (hK _ hj)
    have hp_ge_half : 1 / 2 ≤ p (n - 1 - k) := by
      have := hp_lo _ hj
      have : 0 < c₀ / K (n - 1 - k) := div_pos hc₀ hKj_pos
      linarith
    have hp_le1 := hp_hi _ hj
    rw [hq_step k hk]
    have h1 : 0 ≤ 1 - p (n - 1 - k) * q k := by
      nlinarith [mul_le_mul hp_le1 hqk_le hqk_pos.le zero_le_one]
    have h2 : 1 - p (n - 1 - k) * q k ≤ 1 - q k / 2 := by nlinarith
    have hsq : (1 - p (n - 1 - k) * q k) ^ 2 ≤ (1 - q k / 2) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    nlinarith
  have hstep_cushion : ∀ k < n, b k * q k - (q k) ^ 2 ≤ q (k + 1) - q k := by
    intro k hk
    have hj : n - 1 - k < n := by omega
    obtain ⟨hqk_pos, hqk_le⟩ := hq_bounds k (by omega)
    obtain ⟨hbk_pos, hbk_le⟩ := hb_bounds k hk
    let p₀ := (1 + b k) / 2
    have hp₀_eq : p₀ = 1 / 2 + c₀ / K (n - 1 - k) := by dsimp [p₀, b]; ring
    have hp_ge : p₀ ≤ p (n - 1 - k) := by rw [hp₀_eq]; exact hp_lo _ hj
    have hp_le1 := hp_hi _ hj
    have hp₀_le1 : p₀ ≤ 1 := by dsimp [p₀]; linarith
    rw [hq_step k hk]
    have h1 : 0 ≤ 1 - p (n - 1 - k) * q k := by
      nlinarith [mul_le_mul hp_le1 hqk_le hqk_pos.le zero_le_one]
    have h2 : 1 - p (n - 1 - k) * q k ≤ 1 - p₀ * q k := by nlinarith
    have hsq : (1 - p (n - 1 - k) * q k) ^ 2 ≤ (1 - p₀ * q k) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    have hp₀_sq : p₀ ^ 2 ≤ 1 := by
      have hp₀_nn : 0 ≤ p₀ := by dsimp [p₀]; linarith
      nlinarith
    have hmono : 2 * p₀ * q k - p₀ ^ 2 * (q k) ^ 2 ≤
        2 * p (n - 1 - k) * q k - p (n - 1 - k) ^ 2 * (q k) ^ 2 := by nlinarith
    have hdrop : (1 + b k) * q k - (q k) ^ 2 ≤ 2 * p₀ * q k - p₀ ^ 2 * (q k) ^ 2 := by
      have : 2 * p₀ = 1 + b k := by dsimp [p₀]; ring
      nlinarith [sq_nonneg (q k)]
    linarith
  -- Step 3: First crossing `n'` below `δ` and last time `k_star` above `2δ` (kept opaque via `obtain`).
  have hex_n'_full : ∃ n' : ℕ, (n' ≤ n ∧ q n' ≤ δ) ∧ ∀ k < n', δ < q k := by
    have hex_n' : ∃ k, k ≤ n ∧ q k ≤ δ := ⟨n, le_rfl, hδ_eq.le⟩
    refine ⟨Nat.find hex_n', Nat.find_spec hex_n', ?_⟩
    intro k hk
    by_contra! hle
    exact Nat.find_min hex_n' hk ⟨hk.le.trans (Nat.find_spec hex_n').1, hle⟩
  obtain ⟨n', hn'_spec, hn'_min⟩ := hex_n'_full
  have hn'_pos : 1 ≤ n' := by
    by_contra! hz
    have hz0 : n' = 0 := by omega
    have hq0_le : q 0 ≤ δ := hz0 ▸ hn'_spec.2
    linarith [hq0]
  have hex_kstar_full : ∃ k_star : ℕ, (k_star < n' ∧ 2 * δ ≤ q k_star) ∧
      ∀ j, k_star < j → j < n' → q j < 2 * δ := by
    let P2 : ℕ → Prop := fun k => k < n' ∧ 2 * δ ≤ q k
    have hP2_zero : P2 0 := ⟨by omega, by rw [hq0]; linarith⟩
    refine ⟨Nat.findGreatest P2 n', Nat.findGreatest_spec (Nat.zero_le n') hP2_zero, ?_⟩
    intro j hj_gt hj_lt
    by_contra! hge
    have hpj : P2 j := ⟨hj_lt, hge⟩
    have hle : j ≤ Nat.findGreatest P2 n' := Nat.le_findGreatest hj_lt.le hpj
    omega
  obtain ⟨k_star, hk_star_spec, hk_star_max⟩ := hex_kstar_full
  -- Check `q (k_star + 1) ≥ 2δ - δ² > δ`, forcing `k_star + 2 ≤ n'`.
  have hq_kstar_succ : 2 * δ - δ ^ 2 ≤ q (k_star + 1) := by
    have hk_lt_n : k_star < n := hk_star_spec.1.trans_le hn'_spec.1
    have hfair := hstep_fair k_star hk_lt_n
    obtain ⟨_, hqk_le1⟩ := hq_bounds k_star hk_lt_n.le
    have h2d : 2 * δ ≤ q k_star := hk_star_spec.2
    -- `x - x^2/4` is increasing on `[0, 1]` because `(q - 2δ)(1 - (q + 2δ)/4) ≥ 0`.
    have hinc : 2 * δ - (2 * δ) ^ 2 / 4 ≤ q k_star - (q k_star) ^ 2 / 4 := by
      nlinarith
    linarith
  have hk_star_two : k_star + 2 ≤ n' := by
    by_contra! hlt
    have heq : k_star + 1 = n' := by omega
    have hle : q (k_star + 1) ≤ δ := heq ▸ hn'_spec.2
    nlinarith
  -- Step 4: Telescoping across the dyadic window `I = Ico (k_star + 1) n'` (`M ≥ 1` steps).
  let I := Finset.Ico (k_star + 1) n'
  let M : ℕ := n' - (k_star + 1)
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hI_card : I.card = M := by simp [I, M]
  have htel : ∑ j ∈ I, (q (j + 1) - q j) = q n' - q (k_star + 1) := by
    dsimp [I]
    exact Finset.sum_Ico_sub q (by omega : k_star + 1 ≤ n')
  have hterm_lb : ∀ j ∈ I, δ * b j - 4 * δ ^ 2 < q (j + 1) - q j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_lt_n : j < n := hj.2.trans_le hn'_spec.1
    have hqj_gt : δ < q j := hn'_min j hj.2
    have hqj_lt : q j < 2 * δ := hk_star_max j (by omega) hj.2
    have hbj_pos : 0 < b j := (hb_bounds j hj_lt_n).1
    have hcush := hstep_cushion j hj_lt_n
    have h1 : δ * b j < b j * q j := by nlinarith
    have h2 : (q j) ^ 2 < 4 * δ ^ 2 := by nlinarith
    linarith
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by rw [hI_card]; omega)
  have hsum_strict : ∑ j ∈ I, (δ * b j - 4 * δ ^ 2) < ∑ j ∈ I, (q (j + 1) - q j) :=
    Finset.sum_lt_sum_of_nonempty hI_nonempty hterm_lb
  have hsum_lhs : ∑ j ∈ I, (δ * b j - 4 * δ ^ 2) = δ * (∑ j ∈ I, b j) - 4 * δ ^ 2 * (M : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hI_card, nsmul_eq_mul]
    ring
  have hsum_rhs : q n' - q (k_star + 1) ≤ -δ * (1 - δ) := by
    nlinarith [hn'_spec.2, hq_kstar_succ]
  have hkey_mul : δ * ((1 - δ) + ∑ j ∈ I, b j) < δ * (4 * δ * (M : ℝ)) := by
    nlinarith [hsum_strict, htel, hsum_lhs, hsum_rhs]
  have hkey : (1 - δ) + ∑ j ∈ I, b j < 4 * δ * (M : ℝ) :=
    lt_of_mul_lt_mul_left hkey_mul hδ_pos.le
  have hsum_b_pos : 0 < ∑ j ∈ I, b j :=
    Finset.sum_pos (fun j hj => (hb_bounds j ((Finset.mem_Ico.mp hj).2.trans_le hn'_spec.1)).1) hI_nonempty
  have hM_lb : 3 / (16 * δ) < (M : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- Step 5: Tangent-line AM-GM (`log x ≤ x - 1`) on `bBar = (∑_{j ∈ I} b_j) / M`.
  let bBar : ℝ := (∑ j ∈ I, b j) / (M : ℝ)
  have hbBar_pos : 0 < bBar := div_pos hsum_b_pos hM_real_pos
  have hbBar_lt : bBar < 4 * δ := by
    dsimp [bBar]
    rw [div_lt_iff₀ hM_real_pos]
    linarith
  have hjensen_term : ∀ j ∈ I,
      Real.log (1 / bBar) + 1 - b j / bBar ≤ Real.log (1 / b j) := by
    intro j hj
    have hbj_pos : 0 < b j := (hb_bounds j ((Finset.mem_Ico.mp hj).2.trans_le hn'_spec.1)).1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hbj_pos hbBar_pos)
    have hlog_eq : Real.log (b j / bBar) = Real.log (1 / bBar) - Real.log (1 / b j) := by
      rw [Real.log_div hbj_pos.ne' hbBar_pos.ne', one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    linarith
  have hjensen : (M : ℝ) * Real.log (1 / bBar) ≤ ∑ j ∈ I, Real.log (1 / b j) := by
    have hsum := Finset.sum_le_sum hjensen_term
    have hlhs_eq : ∑ j ∈ I, (Real.log (1 / bBar) + 1 - b j / bBar) = (M : ℝ) * Real.log (1 / bBar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        hI_card, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.sum_div]
      have hdiv : (∑ j ∈ I, b j) / bBar = (M : ℝ) := by
        dsimp [bBar]
        field_simp [hsum_b_pos.ne', hM_real_pos.ne']
      rw [hdiv]
      ring
    linarith
  -- Step 6: Reindex `I` into `range n` via `j ↦ n - 1 - j` and conclude.
  let f_idx : ℕ → ℕ := fun j => n - 1 - j
  have hinj_I : Set.InjOn f_idx (I : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, I, Finset.mem_Ico] at hx hy
    have hxn : x < n := hx.2.trans_le hn'_spec.1
    have hyn : y < n := hy.2.trans_le hn'_spec.1
    dsimp only [f_idx] at hxy
    omega
  have himg_sub : I.image f_idx ⊆ range n := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have hj_lt_n : j < n := (Finset.mem_Ico.mp hj).2.trans_le hn'_spec.1
    rw [Finset.mem_range]
    dsimp only [f_idx]
    omega
  have hlog_nonneg : ∀ l ∈ range n, 0 ≤ Real.log (K l / (2 * c₀)) := by
    intro l hl
    apply Real.log_nonneg
    have hKl := hK l (Finset.mem_range.mp hl)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have himg_eq : ∑ l ∈ I.image f_idx, Real.log (K l / (2 * c₀)) =
      ∑ j ∈ I, Real.log (K (f_idx j) / (2 * c₀)) :=
    Finset.sum_image hinj_I
  have hsub_sum : ∑ j ∈ I, Real.log (1 / b j) ≤ ∑ l ∈ range n, Real.log (K l / (2 * c₀)) := by
    calc ∑ j ∈ I, Real.log (1 / b j)
        = ∑ j ∈ I, Real.log (K (f_idx j) / (2 * c₀)) := by
            apply Finset.sum_congr rfl
            intro j _
            dsimp only [b, f_idx]
            rw [one_div_div]
      _ = ∑ l ∈ I.image f_idx, Real.log (K l / (2 * c₀)) := himg_eq.symm
      _ ≤ ∑ l ∈ range n, Real.log (K l / (2 * c₀)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun l hl _ => hlog_nonneg l hl)
  have h1_4d : 1 ≤ 1 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_4d_nonneg : 0 ≤ Real.log (1 / (4 * δ)) := Real.log_nonneg h1_4d
  have hlog_mono : Real.log (1 / (4 * δ)) ≤ Real.log (1 / bBar) := by
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hbBar_pos hbBar_lt.le
  have hprod_lb : (3 / (16 * δ)) * Real.log (1 / (4 * δ)) ≤ (M : ℝ) * Real.log (1 / bBar) := by
    apply mul_le_mul hM_lb.le hlog_mono hlog_4d_nonneg hM_real_pos.le
  have htotal : (3 / (16 * δ)) * Real.log (1 / (4 * δ)) ≤ ∑ l ∈ range n, Real.log (K l / (2 * c₀)) :=
    hprod_lb.trans (hjensen.trans hsub_sum)
  calc (3 * c₁ / (16 * δ)) * Real.log (1 / (4 * δ))
      = c₁ * ((3 / (16 * δ)) * Real.log (1 / (4 * δ))) := by ring
    _ ≤ c₁ * (∑ l ∈ range n, Real.log (K l / (2 * c₀))) :=
          mul_le_mul_of_nonneg_left htotal hc₁.le
    _ ≤ Real.log d := hdim

end HallScales
