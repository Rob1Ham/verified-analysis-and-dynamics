import Mathlib.Analysis.Complex.ExponentialBounds
import RiccatiTree
noncomputable section
open Real HallTree
namespace HallScales

/-- Base dimension `d_n = 2^18 · (64n)^(12n + 1)` of the filtration-Riccati construction. -/
def riccatiBaseDim (n : ℕ) : ℕ := 2 ^ 18 * (64 * n) ^ (12 * n + 1)

theorem riccatiBaseDim_one : riccatiBaseDim 1 = 2 ^ 96 := by
  norm_num [riccatiBaseDim]

/-- Every `d ≥ 2^96` lies between consecutive Riccati base dimensions `d_n ≤ d < d_{n+1}`. -/
theorem exists_depth_riccati {d : ℕ} (hd : 2 ^ 96 ≤ d) :
    ∃ n : ℕ, 1 ≤ n ∧ riccatiBaseDim n ≤ d ∧ d < riccatiBaseDim (n + 1) := by
  classical
  let P : ℕ → Prop := fun m => riccatiBaseDim m ≤ d
  have hP1 : P 1 := by
    change riccatiBaseDim 1 ≤ d
    rw [riccatiBaseDim_one]; exact hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  refine ⟨Nat.findGreatest P d, Nat.le_findGreatest hd1 hP1, Nat.findGreatest_spec hd1 hP1, ?_⟩
  by_contra h
  have hnext : P (Nat.findGreatest P d + 1) := not_lt.mp h
  let m := Nat.findGreatest P d + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_lt_base : m < riccatiBaseDim m := by
    unfold riccatiBaseDim
    have h64 : m < 64 * m := by omega
    have hp : 64 * m ≤ (64 * m) ^ (12 * m + 1) := Nat.le_self_pow (by omega) _
    have hm18 : (64 * m) ^ (12 * m + 1) ≤ 2 ^ 18 * (64 * m) ^ (12 * m + 1) :=
      Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have hm_le_d : m ≤ d := hm_lt_base.le.trans hnext
  have := Nat.le_findGreatest hm_le_d hnext
  omega

/-- Elementary rational upper bound `exp(9/16) ≤ 15/8`. -/
theorem exp_nine_sixteenths_le : Real.exp (9 / 16) ≤ 15 / 8 := by
  have hneg : 13 / 16 ≤ Real.exp (-(3 / 16 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(3 / 16 : ℝ))]
  have hprod : Real.exp (3 / 16 : ℝ) * Real.exp (-(3 / 16 : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (3 / 16 : ℝ) := (Real.exp_pos _).le
  have h3_16 : Real.exp (3 / 16 : ℝ) ≤ 16 / 13 := by
    nlinarith [mul_le_mul_of_nonneg_left hneg hpos]
  have hcube : Real.exp (9 / 16 : ℝ) = (Real.exp (3 / 16 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp (9 / 16 : ℝ)
      = (Real.exp (3 / 16 : ℝ)) ^ 3 := hcube
    _ ≤ (16 / 13 : ℝ) ^ 3 := pow_le_pow_left₀ hpos h3_16 3
    _ ≤ 15 / 8 := by norm_num

theorem pow_bias_le_fifteen_eighths {n : ℕ} (hn : 1 ≤ n) :
    (1 + 9 / (16 * (n : ℝ))) ^ n ≤ 15 / 8 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 + 9 / (16 * (n : ℝ)) ≤ Real.exp (9 / (16 * (n : ℝ))) := by
    linarith [Real.add_one_le_exp (9 / (16 * (n : ℝ)))]
  have hbase_nn : 0 ≤ 1 + 9 / (16 * (n : ℝ)) := by positivity
  calc (1 + 9 / (16 * (n : ℝ))) ^ n
      ≤ (Real.exp (9 / (16 * (n : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nn h1 n
    _ = Real.exp ((n : ℝ) * (9 / (16 * (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (9 / 16) := by congr 1; field_simp [hn_pos.ne']
    _ ≤ 15 / 8 := exp_nine_sixteenths_le

/-- Uniform strictly-sub-unit bound `q_n^* + 5/(2048n) ≤ 1955/2048 < 1` across all `n ≥ 1`
(attained with equality at `n = 1`). -/
theorem riccati_bound_le_1955_div_2048 {n : ℕ} (hn : 1 ≤ n) :
    riccatiSurvival (1 / 2 + 9 / (32 * (n : ℝ))) n + 5 / (2048 * (n : ℝ)) ≤ 1955 / 2048 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | hn4
  · norm_num [riccatiSurvival]
  · norm_num [riccatiSurvival]
  · norm_num [riccatiSurvival]
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have h9_nn : (0 : ℝ) ≤ 9 / (32 * (n : ℝ)) := by positivity
    have hp_half : (1 / 2 : ℝ) ≤ 1 / 2 + 9 / (32 * (n : ℝ)) := by linarith only [h9_nn]
    have hp_lt1 : 1 / 2 + 9 / (32 * (n : ℝ)) < 1 := by
      have h9 : 9 / (32 * (n : ℝ)) ≤ 9 / 32 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hn4_r])
      linarith only [h9]
    have hclosed := riccati_survival_bound hp_half hp_lt1 n
    have h2p : 2 * (1 / 2 + 9 / (32 * (n : ℝ))) = 1 + 9 / (16 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [h2p] at hclosed
    have hpow := pow_bias_le_fifteen_eighths hn
    have h4 : 4 / ((n : ℝ) + 4) ≤ 4 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hn4_r])
    have h5 : 5 / (2048 * (n : ℝ)) ≤ 5 / (2048 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hn4_r])
    have hpow_nn : 0 ≤ (1 + 9 / (16 * (n : ℝ))) ^ n := by positivity
    have hprod : (4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n ≤ (4 / 8) * (15 / 8) :=
      mul_le_mul h4 hpow hpow_nn (by norm_num)
    linarith only [hclosed, hprod, h5]

/-- Every-dimension `152 log(log d) / log d` upper bound across all `d ≥ 2^96` when `d_n ≤ d < d_{n+1}`. -/
theorem riccati_log_log_bound {n d : ℕ} (hn : 1 ≤ n) (hd96 : 2 ^ 96 ≤ d)
    (hlo : riccatiBaseDim n ≤ d) (hhi : d < riccatiBaseDim (n + 1)) :
    (4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n + 5 / (2048 * (n : ℝ)) ≤
      152 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) := by
  let m : ℕ := n + 1
  have hm2 : 2 ≤ m := by omega
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := by
    have : 0 < d := lt_of_lt_of_le (by norm_num) hd96
    exact_mod_cast this
  -- 1. `exp 4 < 64`, so `4 < log (64n)` and `4 < log (log d)`.
  have hexp4_lt : Real.exp 4 < 64 := by
    have he1 : Real.exp 1 < 11 / 4 := by
      linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      simp [Real.exp_nat_mul]
    calc Real.exp 4 = (Real.exp 1) ^ 4 := he4
      _ < (11 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
      _ < 64 := by norm_num
  have hlog64_gt4 : 4 < Real.log 64 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp4_lt
  have hlog_d_gt64 : 64 < Real.log (d : ℝ) := by
    have hd_ge : (2 : ℝ) ^ 96 ≤ (d : ℝ) := by exact_mod_cast hd96
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h96 : 96 * Real.log 2 ≤ Real.log (d : ℝ) := by
      have h := Real.log_le_log (by positivity) hd_ge
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hlog_d_pos : 0 < Real.log (d : ℝ) := by linarith
  have hloglog_d_gt4 : 4 < Real.log (Real.log (d : ℝ)) := by
    calc 4 < Real.log 64 := hlog64_gt4
      _ < Real.log (Real.log (d : ℝ)) := Real.log_lt_log (by norm_num) hlog_d_gt64
  -- 2. Upper bound `log d ≤ 14 m log(64 m)` from `d < 2^18 · (64m)^(12m+1) ≤ (64m)^(14m)`.
  have hd_le_pow : d ≤ (64 * m) ^ (14 * m) := by
    have h18 : 2 ^ 18 ≤ (64 * m) ^ 3 := by
      calc 2 ^ 18 ≤ 128 ^ 3 := by norm_num
        _ ≤ (64 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hprod1 : riccatiBaseDim m ≤ (64 * m) ^ (12 * m + 4) := by
      unfold riccatiBaseDim
      calc 2 ^ 18 * (64 * m) ^ (12 * m + 1)
          ≤ (64 * m) ^ 3 * (64 * m) ^ (12 * m + 1) := Nat.mul_le_mul_right _ h18
        _ = (64 * m) ^ (12 * m + 4) := by rw [← pow_add]; congr 1; omega
    have hprod2 : (64 * m) ^ (12 * m + 4) ≤ (64 * m) ^ (14 * m) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hhi.le.trans (hprod1.trans hprod2)
  have hlog_d_upper : Real.log (d : ℝ) ≤ 14 * (m : ℝ) * Real.log (64 * (m : ℝ)) := by
    have hdr : (d : ℝ) ≤ (64 * (m : ℝ)) ^ (14 * m) := by exact_mod_cast hd_le_pow
    have h := Real.log_le_log hd_pos hdr
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  -- 3. Lower bound `24 m < log d`, hence `64 m < 3 log d`.
  have h24m_lt_logd : 24 * (m : ℝ) < Real.log (d : ℝ) := by
    have hpow_le_d : (64 * n) ^ (12 * n + 1) ≤ d := by
      refine le_trans ?_ hlo
      unfold riccatiBaseDim
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    have hpow_r : (64 * (n : ℝ)) ^ (12 * n + 1) ≤ (d : ℝ) := by exact_mod_cast hpow_le_d
    have hlog_lb : ((12 * n + 1 : ℕ) : ℝ) * Real.log (64 * (n : ℝ)) ≤ Real.log (d : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow_r
      rwa [Real.log_pow] at h
    have hlog64n : 4 < Real.log (64 * (n : ℝ)) := by
      calc 4 < Real.log 64 := hlog64_gt4
        _ ≤ Real.log (64 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith only [hn_r])
    have hm_cast : (m : ℝ) = (n : ℝ) + 1 := by dsimp [m]; push_cast; ring
    push_cast at hlog_lb
    nlinarith only [hlog_lb, hlog64n, hm_cast, hn_r]
  have h64m_lt_3logd : 64 * (m : ℝ) < 3 * Real.log (d : ℝ) := by linarith only [h24m_lt_logd]
  -- 4. `log 3 < 6/5`, so `log(64m) < (13/10) log(log d)` and `log d ≤ (91/5) m log(log d)`.
  have hlog3_lt : Real.log 3 < 6 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he35 : 89 / 50 ≤ Real.exp (3 / 5 : ℝ) := by
      have hquad := Real.sum_le_exp_of_nonneg (x := (3 / 5 : ℝ)) (by norm_num) 3
      have hsum3 : (∑ i ∈ Finset.range 3, (3 / 5 : ℝ) ^ i / (i.factorial : ℝ)) = 89 / 50 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have he65 : Real.exp (6 / 5 : ℝ) = (Real.exp (3 / 5 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc (3 : ℝ) < (89 / 50 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (3 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) he35 2
      _ = Real.exp (6 / 5 : ℝ) := he65.symm
  have hlog64m_le : Real.log (64 * (m : ℝ)) ≤ (13 / 10) * Real.log (Real.log (d : ℝ)) := by
    have h1 : Real.log (64 * (m : ℝ)) ≤ Real.log (3 * Real.log (d : ℝ)) :=
      Real.log_le_log (by positivity) h64m_lt_3logd.le
    rw [Real.log_mul (by norm_num) hlog_d_pos.ne'] at h1
    linarith
  have hlog_d_bound : Real.log (d : ℝ) ≤ (91 / 5) * (m : ℝ) * Real.log (Real.log (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog64m_le (show 0 ≤ 14 * (m : ℝ) by positivity)
    linarith
  -- 5. Combine with `m · ((4/(n+4))(1 + 9/(16n))^n + 5/(2048n)) ≤ 8` and `8 · (91/5) = 145.6 ≤ 152`.
  have hpow := pow_bias_le_fifteen_eighths hn
  have hm_cast : (m : ℝ) = (n : ℝ) + 1 := by dsimp [m]; push_cast; ring
  have hterm1 : (m : ℝ) * ((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n) ≤ 15 / 2 := by
    have hfrac : (m : ℝ) * (4 / ((n : ℝ) + 4)) ≤ 4 := by
      rw [hm_cast, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith only [hn_r]
    have hpow_nn : 0 ≤ (1 + 9 / (16 * (n : ℝ))) ^ n := by positivity
    calc (m : ℝ) * ((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n)
        = ((m : ℝ) * (4 / ((n : ℝ) + 4))) * (1 + 9 / (16 * (n : ℝ))) ^ n := by ring
      _ ≤ 4 * (15 / 8) := mul_le_mul hfrac hpow hpow_nn (by norm_num)
      _ = 15 / 2 := by norm_num
  have hterm2 : (m : ℝ) * (5 / (2048 * (n : ℝ))) ≤ 1 / 2 := by
    rw [hm_cast, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hn_r]
  have hm_lhs : (m : ℝ) * ((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n + 5 / (2048 * (n : ℝ))) ≤ 8 := by
    linarith only [hterm1, hterm2, show (m : ℝ) * ((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n +
      5 / (2048 * (n : ℝ))) = (m : ℝ) * ((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n) +
      (m : ℝ) * (5 / (2048 * (n : ℝ))) by ring]
  rw [le_div_iff₀ hlog_d_pos]
  have hprod := mul_le_mul hm_lhs hlog_d_bound hlog_d_pos.le (by norm_num)
  have hpos_m : 0 < (m : ℝ) := by positivity
  have hkey : (m : ℝ) * (((4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n + 5 / (2048 * (n : ℝ))) *
      Real.log (d : ℝ)) ≤ (m : ℝ) * (152 * Real.log (Real.log (d : ℝ))) := by
    nlinarith only [hprod, hloglog_d_gt4, hpos_m]
  exact le_of_mul_le_mul_left hkey hpos_m

end HallScales
