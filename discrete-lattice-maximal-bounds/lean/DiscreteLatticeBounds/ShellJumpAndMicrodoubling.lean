/-
# Combinatorial Active-Shell Freeze and Bipartite Shell-Jump Bounds on `ℤ^d`

This module formalizes exact combinatorial properties of discrete Euclidean balls
`B_k^d = {z ∈ ℤ^d : ∑_{j=1}^d z_j² ≤ k}`, discrete Euclidean spheres
`S_m^d = {z ∈ ℤ^d : ∑_{j=1}^d z_j² = m}`, and discrete `ℓ₁^d` Delannoy cross-polytopes:

1. **Exact Active-Shell Freeze on `(ℤ^d, ‖·‖₂)` vs. Continuum Failure:**
   For every `d ≥ 1` (in particular `d ≥ 2`) and `1 ≤ k ≤ d`,
   `⌊k (1 + 1 / (3d))²⌋₊ = k`, so `B_2(0, (1 + 1/(3d))√k) ∩ ℤ^d = B_2(0, √k) ∩ ℤ^d` and the
   active-shell `(3d)`-microdoubling constant equals `1` identically across `1 ≤ R = √k ≤ √d`.
   By contrast, at continuum radii `r = 1 - ε` (`0 < ε ≤ 1 / (3d + 1)`), the unthickened ball
   contains only `{0}` (cardinality `1`) whereas the `(1 + 1/(3d))`-thickened ball equals `B_1^d`
   of cardinality `2d + 1`.
2. **Active-Shell `(2d)`-Microdoubling on Delannoy Cross-Polytopes `(ℤ^d, ‖·‖₁)`:**
   Exact shell freeze `D(d, ⌊m(1 + 1/(2d))⌋₊) = D(d, m)` for `1 ≤ m < 2d`, and macroscopic bound
   `D(d, ⌊m(1 + 1/(2d))⌋₊) < e^{3/4} D(d, m)` for `m ≥ 2d²`.
3. **Sub-Mesoscopic Bipartite Shell-Jump Lower Bound, Cumulative Ball Jump, & Minkowski Sum:**
   Double-counting zero-to-`±1` coordinate incidences between `S_m^d` and `S_{m+1}^d` proves
   `2(d - m) |S_m^d| ≤ (m + 1) |S_{m+1}^d|` for all `0 ≤ m ≤ d`. Consequently, for all `k` with
   `3k + 1 < 2d`, `|B_{k+1}^d| / |B_k^d| > 2(d - k) / (k + 1)` (in particular `|B_{k+1}^d| > 4 |B_k^d|`
   whenever `3(k + 1) ≤ d`), and `B_{k+1}^d ⊆ B_k^d + B_1^d` for all `d, k ≥ 0`.

## References
* A. Naor & T. Tao, *J. Funct. Anal.* **259** (2010), 731–779 (`Lemma 3.1, p. 746`; `Theorem 4.1, p. 753`).
* A. Naor, *Proc. 28th ACM-SIAM SODA* (2017), 690–709 (`Theorems 1.1–1.2, pp. 691–692`).
* M. Hormozi, J. Niksiński, & B. Wróbel, `arXiv:2609.10763v1` (2026), `Lemma 14, pp. 23–25`.
-/
import DiscreteLatticeBounds.DiscreteCrossPolytopeResolvent
import DiscreteLatticeBounds.DiscreteLatticeBalls

open Set MeasureTheory Real
open scoped BigOperators

namespace DiscreteLatticeBounds

/-! ## 1. Exact Active-Shell Freeze on `(ℤ^d, ‖·‖₂)` vs. Continuum Radius Jump -/

/-- For every `d ≥ 1` and `1 ≤ k ≤ d`, thickening `√k` by `1 + 1 / (3d)` never crosses the next
integer squared-norm shell: `⌊k (1 + 1 / (3d))²⌋₊ = k`. -/
theorem floor_active_shell_thickening_eq {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊ = k := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkd_r : (k : ℝ) ≤ d := by exact_mod_cast hkd
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (1 + 1 / (3 * (d : ℝ))) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + 1 / (3 * (d : ℝ)) := by
        linarith [div_pos one_pos (by positivity : 0 < 3 * (d : ℝ))]
      nlinarith
    nlinarith
  · have hexp :
        (k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2 - (k : ℝ) =
          ((k : ℝ) * (6 * (d : ℝ) + 1)) / (9 * (d : ℝ) ^ 2) := by
      field_simp [hd0.ne']
      ring
    have hlt1 : ((k : ℝ) * (6 * (d : ℝ) + 1)) / (9 * (d : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith

private lemma sum_real_sq_eq_natCast {d : ℕ} (z : Fin d → ℤ) :
    (∑ j : Fin d, ((z j : ℝ)) ^ 2) = ((∑ j : Fin d, (z j).natAbs ^ 2 : ℕ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

/-- **Exact Active-Shell Freeze on `(ℤ^d, ‖·‖₂)`:**
For every `d ≥ 1` (in particular `d ≥ 2`) and `1 ≤ k ≤ d`, the `(1 + 1/(3d))`-thickened discrete
Euclidean ball around `0` coincides with the unthickened ball `B_k^d`, both as a `Set (Fin d → ℤ)`
and as a `Finset (Fin d → ℤ)`, giving active-shell microdoubling ratio identically `1`. -/
theorem discreteEuclidBall_active_shell_freeze {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    discreteEuclidBall d ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊ = discreteEuclidBall d k ∧
      {z : Fin d → ℤ |
          (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤
            ((1 + 1 / (3 * (d : ℝ))) * Real.sqrt (k : ℝ)) ^ 2} =
        {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ (Real.sqrt (k : ℝ)) ^ 2} ∧
      ((discreteEuclidBall d ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊).card : ℝ) /
          ((discreteEuclidBall d k).card : ℝ) = 1 := by
  have hfl := floor_active_shell_thickening_eq hd hk1 hkd
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc_pos : (0 : ℝ) < (discreteEuclidBall d k).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k
  refine ⟨by rw [hfl], ?_, by rw [hfl, div_self hc_pos.ne']⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [mul_pow, Real.sq_sqrt hk_nn, mul_comm ((1 + 1 / (3 * (d : ℝ))) ^ 2) (k : ℝ),
    sum_real_sq_eq_natCast z]
  have hR_nn : 0 ≤ (k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2 := by positivity
  constructor
  · intro hz
    have hnat : (∑ j : Fin d, (z j).natAbs ^ 2) ≤ ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊ :=
      (Nat.le_floor_iff hR_nn).mpr hz
    rw [hfl] at hnat
    exact_mod_cast hnat
  · intro hz
    have hnat : (∑ j : Fin d, (z j).natAbs ^ 2) ≤ k := by exact_mod_cast hz
    rw [← hfl] at hnat
    exact (Nat.le_floor_iff hR_nn).mp hnat

/-- **Continuum Radius Jump Contrast at `r = 1 - ε`:**
For any `d ≥ 1` and `0 < ε ≤ 1 / (3d + 1)`, setting `r = 1 - ε ∈ (0, 1)` gives
`{z ∈ ℤ^d : ∑ z_j² ≤ r²} = {0}` (cardinality `1`), whereas the `(1 + 1/(3d))`-thickened ball
`{z ∈ ℤ^d : ∑ z_j² ≤ ((1 + 1/(3d)) r)²}` equals `discreteEuclidBall d 1` of cardinality `2d + 1`. -/
theorem continuum_radius_below_one_microdoubling_jump {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (3 * (d : ℝ) + 1)) :
    let r : ℝ := 1 - ε
    ⌊r ^ 2⌋₊ = 0 ∧
      ⌊((1 + 1 / (3 * (d : ℝ))) * r) ^ 2⌋₊ = 1 ∧
      (discreteEuclidBall d ⌊r ^ 2⌋₊).card = 1 ∧
      (discreteEuclidBall d ⌊((1 + 1 / (3 * (d : ℝ))) * r) ^ 2⌋₊).card = 2 * d + 1 ∧
      {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ r ^ 2} = ({0} : Set (Fin d → ℤ)) ∧
      {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ ((1 + 1 / (3 * (d : ℝ))) * r) ^ 2} =
        (discreteEuclidBall d 1 : Set (Fin d → ℤ)) := by
  intro r
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3d1_pos : (0 : ℝ) < 3 * (d : ℝ) + 1 := by positivity
  have hr_ge : 3 * (d : ℝ) / (3 * (d : ℝ) + 1) ≤ r := by
    have h1 : 1 - 1 / (3 * (d : ℝ) + 1) = 3 * (d : ℝ) / (3 * (d : ℝ) + 1) := by
      field_simp [h3d1_pos.ne']
      ring
    dsimp only [r]
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  have hfl0 : ⌊r ^ 2⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    nlinarith
  have hprod_ge1 : 1 ≤ (1 + 1 / (3 * (d : ℝ))) * r := by
    have heq : (1 + 1 / (3 * (d : ℝ))) * (3 * (d : ℝ) / (3 * (d : ℝ) + 1)) = 1 := by
      field_simp [hd0.ne', h3d1_pos.ne']
    calc (1 : ℝ) = (1 + 1 / (3 * (d : ℝ))) * (3 * (d : ℝ) / (3 * (d : ℝ) + 1)) := heq.symm
      _ ≤ (1 + 1 / (3 * (d : ℝ))) * r :=
          mul_le_mul_of_nonneg_left hr_ge (by positivity)
  have hprod_lt : (1 + 1 / (3 * (d : ℝ))) * r < 4 / 3 := by
    have h13 : 1 + 1 / (3 * (d : ℝ)) ≤ 4 / 3 := by
      have : 1 / (3 * (d : ℝ)) ≤ 1 / 3 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    nlinarith
  have hfl1 : ⌊((1 + 1 / (3 * (d : ℝ))) * r) ^ 2⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (sq_nonneg _)]
    push_cast
    exact ⟨by nlinarith [hprod_ge1], by nlinarith [hprod_ge1, hprod_lt]⟩
  refine ⟨hfl0, hfl1, ?_, ?_, ?_, ?_⟩
  · rw [hfl0, card_discreteEuclidBall_zero]
  · rw [hfl1, card_discreteEuclidBall_one]
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sum_real_sq_eq_natCast z]
    constructor
    · intro hz
      have hnat : (∑ j : Fin d, (z j).natAbs ^ 2) ≤ ⌊r ^ 2⌋₊ :=
        (Nat.le_floor_iff (sq_nonneg r)).mpr hz
      rw [hfl0, Nat.le_zero, Finset.sum_eq_zero_iff] at hnat
      ext j
      have hj := hnat j (Finset.mem_univ j)
      have ha0 : (z j).natAbs = 0 := by nlinarith
      exact Int.natAbs_eq_zero.mp ha0
    · rintro rfl
      simp [sq_nonneg r]
  · ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_discreteEuclidBall_iff,
      sum_real_sq_eq_natCast z]
    rw [← Nat.le_floor_iff (sq_nonneg _), hfl1]

/-! ## 2. Active-Shell `(2d)`-Microdoubling on Delannoy Cross-Polytopes `(ℤ^d, ‖·‖₁)` -/

/-- Exact active-shell freeze `D(d, ⌊m(1 + 1/(2d))⌋₊) = D(d, m)` for `1 ≤ m < 2d`, and macroscopic
`(2d)`-microdoubling bound `D(d, ⌊m(1 + 1/(2d))⌋₊) < e^{3/4} D(d, m)` for `m ≥ 2d²`. -/
theorem delannoy_active_shell_freeze_and_macroscopic_bound {d : ℕ} (hd : 1 ≤ d) :
    (∀ m : ℕ, 1 ≤ m → m < 2 * d →
      ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ = m ∧
        delannoy d ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ = delannoy d m) ∧
    (∀ m : ℕ, 2 * d ^ 2 ≤ m →
      (delannoy d ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ : ℝ) <
        Real.exp (3 / 4 : ℝ) * (delannoy d m : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · intro m _ hmd
    have hfl : ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ = m := by
      rw [Nat.floor_eq_iff (by positivity)]
      have hm_lt : (m : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hmd
      have hexp : (m : ℝ) * (1 + 1 / (2 * (d : ℝ))) = (m : ℝ) + (m : ℝ) / (2 * (d : ℝ)) := by ring
      rw [hexp]
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      have hdiv_lt : (m : ℝ) / (2 * (d : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hm_lt
      linarith
    exact ⟨hfl, by rw [hfl]⟩
  · intro m hm
    set m' := ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊
    have hm_pos_nat : 0 < m := by nlinarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
    have hm_ge : 2 * (d : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    have hm'_le : (m' : ℝ) ≤ (m : ℝ) * (1 + 1 / (2 * (d : ℝ))) :=
      Nat.floor_le (by positivity)
    have hup := delannoy_upper_volume_nat d m'
    have hlow := delannoy_lower_volume_nat hd m
    have hbase_le :
        2 * (m' : ℝ) + (d : ℝ) ≤ (2 * (m : ℝ)) * (1 + 3 / (4 * (d : ℝ))) := by
      have h1 : 2 * (m' : ℝ) + (d : ℝ) ≤ 2 * (m : ℝ) + (m : ℝ) / (d : ℝ) + (d : ℝ) := by
        have hmul_eq :
            2 * ((m : ℝ) * (1 + 1 / (2 * (d : ℝ)))) = 2 * (m : ℝ) + (m : ℝ) / (d : ℝ) := by
          calc 2 * ((m : ℝ) * (1 + 1 / (2 * (d : ℝ))))
              = 2 * (m : ℝ) + (m : ℝ) * (2 / (2 * (d : ℝ))) := by ring
            _ = 2 * (m : ℝ) + (m : ℝ) / (d : ℝ) := by
                have : 2 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by field_simp [hd0.ne']
                rw [this, mul_one_div]
        linarith
      have h2 : (d : ℝ) ≤ (m : ℝ) / (2 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3 : 2 * (m : ℝ) + (m : ℝ) / (d : ℝ) + (m : ℝ) / (2 * (d : ℝ)) =
          (2 * (m : ℝ)) * (1 + 3 / (4 * (d : ℝ))) := by
        have h4 : 1 / (d : ℝ) + 1 / (2 * (d : ℝ)) = 3 / (2 * (d : ℝ)) := by
          field_simp [hd0.ne']; ring
        have h5 : 2 * (3 / (4 * (d : ℝ))) = 3 / (2 * (d : ℝ)) := by
          field_simp [hd0.ne']; ring
        calc 2 * (m : ℝ) + (m : ℝ) / (d : ℝ) + (m : ℝ) / (2 * (d : ℝ))
            = 2 * (m : ℝ) + (m : ℝ) * (1 / (d : ℝ) + 1 / (2 * (d : ℝ))) := by ring
          _ = 2 * (m : ℝ) + (m : ℝ) * (3 / (2 * (d : ℝ))) := by rw [h4]
          _ = 2 * (m : ℝ) + (m : ℝ) * (2 * (3 / (4 * (d : ℝ)))) := by rw [h5]
          _ = (2 * (m : ℝ)) * (1 + 3 / (4 * (d : ℝ))) := by ring
      linarith
    have hpow_lt_exp : (1 + 3 / (4 * (d : ℝ))) ^ d < Real.exp (3 / 4 : ℝ) := by
      have hlt_step : 1 + 3 / (4 * (d : ℝ)) < Real.exp (3 / (4 * (d : ℝ))) := by
        have h := Real.add_one_lt_exp (by positivity : (3 / (4 * (d : ℝ))) ≠ 0)
        linarith
      calc (1 + 3 / (4 * (d : ℝ))) ^ d
          < (Real.exp (3 / (4 * (d : ℝ)))) ^ d :=
            pow_lt_pow_left₀ hlt_step (by positivity) (by omega)
        _ = Real.exp ((d : ℝ) * (3 / (4 * (d : ℝ)))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp (3 / 4 : ℝ) := by congr 1; field_simp [hd0.ne']
    have hlow_pos : 0 < (2 * (m : ℝ)) ^ d / (d.factorial : ℝ) := by positivity
    calc (delannoy d m' : ℝ)
        ≤ (2 * (m' : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) := hup
      _ ≤ ((2 * (m : ℝ)) * (1 + 3 / (4 * (d : ℝ)))) ^ d / (d.factorial : ℝ) := by
          gcongr
      _ = (1 + 3 / (4 * (d : ℝ))) ^ d * ((2 * (m : ℝ)) ^ d / (d.factorial : ℝ)) := by
          rw [mul_pow]
          ring
      _ < Real.exp (3 / 4 : ℝ) * ((2 * (m : ℝ)) ^ d / (d.factorial : ℝ)) :=
          mul_lt_mul_of_pos_right hpow_lt_exp hlow_pos
      _ ≤ Real.exp (3 / 4 : ℝ) * (delannoy d m : ℝ) :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

/-! ## 3. Exact Sub-Mesoscopic Bipartite Shell-Jump Lower Bound & Minkowski Sum -/

/-- Discrete Euclidean sphere `S_m^d = {z ∈ ℤ^d : ∑_{j=1}^d |z_j|² = m}`. -/
def discreteEuclidSphere (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
    (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 = m)

@[simp]
theorem mem_discreteEuclidSphere_iff {d m : ℕ} {z : Fin d → ℤ} :
    z ∈ discreteEuclidSphere d m ↔ (∑ j : Fin d, (z j).natAbs ^ 2) = m := by
  simp only [discreteEuclidSphere, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  have hj_sq : (z j).natAbs ^ 2 ≤ m := by
    rw [← h]
    exact Finset.single_le_sum (f := fun i : Fin d => (z i).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj_le : (z j).natAbs ≤ (z j).natAbs ^ 2 := by
    set n := (z j).natAbs
    cases n <;> nlinarith
  have hjm : (z j).natAbs ≤ m := le_trans hj_le hj_sq
  omega

@[simp]
theorem card_discreteEuclidSphere_zero (d : ℕ) : (discreteEuclidSphere d 0).card = 1 := by
  have heq : discreteEuclidSphere d 0 = {0} := by
    ext z
    simp only [mem_discreteEuclidSphere_iff, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, Finset.mem_singleton]
    constructor
    · intro hz
      ext j
      have hj := hz j
      have ha0 : (z j).natAbs = 0 := by nlinarith
      exact Int.natAbs_eq_zero.mp ha0
    · rintro rfl j
      simp
  rw [heq, Finset.card_singleton]

theorem card_discreteEuclidSphere_one (d : ℕ) : (discreteEuclidSphere d 1).card = 2 * d := by
  have hdisj : Disjoint ({0} : Finset (Fin d → ℤ)) (discreteEuclidSphere d 1) := by
    rw [Finset.disjoint_singleton_left, mem_discreteEuclidSphere_iff]
    simp
  have hunion : ({0} : Finset (Fin d → ℤ)) ∪ discreteEuclidSphere d 1 = discreteEuclidBall d 1 := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, mem_discreteEuclidSphere_iff,
      mem_discreteEuclidBall_iff]
    constructor
    · rintro (rfl | hz)
      · simp
      · omega
    · intro hz
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h0 | h1
      · left
        rw [Finset.sum_eq_zero_iff] at h0
        ext j
        have hj := h0 j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp (by nlinarith)
      · exact Or.inr h1
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, card_discreteEuclidBall_one] at hc
  omega

/-- **Exact Sub-Mesoscopic Bipartite Shell-Jump Lower Bound (`ℕ` form):**
Double-counting zero-to-`±1` coordinate flips between `S_m^d` and `S_{m+1}^d` proves
`2 * (d - m) * |S_m^d| ≤ (m + 1) * |S_{m+1}^d|` for all `d, m : ℕ`. -/
theorem bipartite_shell_jump_nat (d m : ℕ) :
    2 * (d - m) * (discreteEuclidSphere d m).card ≤
      (m + 1) * (discreteEuclidSphere d (m + 1)).card := by
  let lhsFiber : (Fin d → ℤ) → Finset ((Fin d → ℤ) × Fin d × Bool) := fun z =>
    (((Finset.univ : Finset (Fin d)).filter (fun j => z j = 0)) ×ˢ (Finset.univ : Finset Bool)).map
      ⟨fun jb => (z, jb.1, jb.2), fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact h.2⟩
  let rhsFiber : (Fin d → ℤ) → Finset ((Fin d → ℤ) × Fin d) := fun w =>
    ((Finset.univ : Finset (Fin d)).filter (fun j => (w j).natAbs = 1)).map
      ⟨fun j => (w, j), fun _ _ h => by simp only [Prod.mk.injEq] at h; exact h.2⟩
  let LHS := (discreteEuclidSphere d m).biUnion lhsFiber
  let RHS := (discreteEuclidSphere d (m + 1)).biUnion rhsFiber
  let φ : (Fin d → ℤ) × Fin d × Bool → (Fin d → ℤ) × Fin d :=
    fun p => (Function.update p.1 p.2.1 (if p.2.2 then 1 else -1), p.2.1)
  have hlhs_disj :
      (discreteEuclidSphere d m : Set (Fin d → ℤ)).PairwiseDisjoint lhsFiber := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_left.mpr (fun p hp₁ hp₂ => ?_)
    simp only [lhsFiber, Finset.mem_map, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨⟨_, _⟩, _, rfl⟩
    rcases hp₂ with ⟨⟨_, _⟩, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  have hrhs_disj :
      (discreteEuclidSphere d (m + 1) : Set (Fin d → ℤ)).PairwiseDisjoint rhsFiber := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr (fun q hq₁ hq₂ => ?_)
    simp only [rhsFiber, Finset.mem_map] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, rfl⟩
    rcases hq₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm
  have hlhs_card_ge : 2 * (d - m) * (discreteEuclidSphere d m).card ≤ LHS.card := by
    rw [Finset.card_biUnion hlhs_disj]
    have hfiber : ∀ z ∈ discreteEuclidSphere d m, 2 * (d - m) ≤ (lhsFiber z).card := by
      intro z hz
      rw [mem_discreteEuclidSphere_iff] at hz
      have hcard_f :
          (lhsFiber z).card = ((Finset.univ : Finset (Fin d)).filter (fun j => z j = 0)).card * 2 := by
        simp [lhsFiber]
      let zeros := (Finset.univ : Finset (Fin d)).filter (fun j => z j = 0)
      let nonzeros := (Finset.univ : Finset (Fin d)).filter (fun j => z j ≠ 0)
      have hdisj_zn : Disjoint zeros nonzeros := by
        refine Finset.disjoint_left.mpr (fun j hj₁ hj₂ => ?_)
        exact (Finset.mem_filter.mp hj₂).2 (Finset.mem_filter.mp hj₁).2
      have hunion_zn : zeros ∪ nonzeros = Finset.univ := by
        ext j
        simp only [zeros, nonzeros, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hpart : zeros.card + nonzeros.card = d := by
        have hc := congrArg Finset.card hunion_zn
        rw [Finset.card_union_of_disjoint hdisj_zn, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hnz_le : nonzeros.card ≤ m := by
        calc nonzeros.card
            = ∑ _j ∈ nonzeros, 1 := by simp
          _ ≤ ∑ j ∈ nonzeros, (z j).natAbs ^ 2 := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_ne : z j ≠ 0 := (Finset.mem_filter.mp hj).2
              have h1 : 1 ≤ (z j).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hj_ne)
              nlinarith
          _ ≤ ∑ j : Fin d, (z j).natAbs ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
          _ = m := hz
      change 2 * (d - m) ≤ (lhsFiber z).card
      rw [hcard_f]
      change 2 * (d - m) ≤ zeros.card * 2
      omega
    calc 2 * (d - m) * (discreteEuclidSphere d m).card
        = ∑ _z ∈ discreteEuclidSphere d m, 2 * (d - m) := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring
      _ ≤ ∑ z ∈ discreteEuclidSphere d m, (lhsFiber z).card := Finset.sum_le_sum hfiber
  have hrhs_card_le : RHS.card ≤ (m + 1) * (discreteEuclidSphere d (m + 1)).card := by
    rw [Finset.card_biUnion hrhs_disj]
    have hfiber : ∀ w ∈ discreteEuclidSphere d (m + 1), (rhsFiber w).card ≤ m + 1 := by
      intro w hw
      rw [mem_discreteEuclidSphere_iff] at hw
      have hcard_f :
          (rhsFiber w).card =
            ((Finset.univ : Finset (Fin d)).filter (fun j => (w j).natAbs = 1)).card := by
        simp [rhsFiber]
      rw [hcard_f]
      calc ((Finset.univ : Finset (Fin d)).filter (fun j => (w j).natAbs = 1)).card
          = ∑ _j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => (w j).natAbs = 1), 1 := by simp
        _ = ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j => (w j).natAbs = 1),
              (w j).natAbs ^ 2 := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj1 : (w j).natAbs = 1 := (Finset.mem_filter.mp hj).2
            rw [hj1]; rfl
        _ ≤ ∑ j : Fin d, (w j).natAbs ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = m + 1 := hw
    calc ∑ w ∈ discreteEuclidSphere d (m + 1), (rhsFiber w).card
        ≤ ∑ _w ∈ discreteEuclidSphere d (m + 1), (m + 1) := Finset.sum_le_sum hfiber
      _ = (m + 1) * (discreteEuclidSphere d (m + 1)).card := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring
  have hinj : Set.InjOn φ (LHS : Set ((Fin d → ℤ) × Fin d × Bool)) := by
    rintro ⟨z₁, j₁, b₁⟩ h₁ ⟨z₂, j₂, b₂⟩ h₂ hφ
    have hz₁_zero : z₁ j₁ = 0 := by
      simp only [Finset.mem_coe, LHS, Finset.mem_biUnion, lhsFiber, Finset.mem_map,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h₁
      rcases h₁ with ⟨z, _, ⟨j, _⟩, hj0, heq⟩
      have hz_eq : z = z₁ := congrArg Prod.fst heq
      have hj_eq : j = j₁ := congrArg (Prod.fst ∘ Prod.snd) heq
      subst hz_eq hj_eq
      exact hj0
    have hz₂_zero : z₂ j₂ = 0 := by
      simp only [Finset.mem_coe, LHS, Finset.mem_biUnion, lhsFiber, Finset.mem_map,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h₂
      rcases h₂ with ⟨z, _, ⟨j, _⟩, hj0, heq⟩
      have hz_eq : z = z₂ := congrArg Prod.fst heq
      have hj_eq : j = j₂ := congrArg (Prod.fst ∘ Prod.snd) heq
      subst hz_eq hj_eq
      exact hj0
    dsimp only [φ] at hφ
    injection hφ with hw_eq hj_eq
    subst hj_eq
    have hb_eq : b₁ = b₂ := by
      have hj1 := congr_fun hw_eq j₁
      simp only [Function.update_self] at hj1
      cases b₁ <;> cases b₂ <;> simp at hj1 ⊢
    subst hb_eq
    have hz_eq : z₁ = z₂ := by
      ext i
      by_cases hi : i = j₁
      · subst hi; omega
      · have hi_eq := congr_fun hw_eq i
        simpa [Function.update_of_ne hi] using hi_eq
    subst hz_eq
    rfl
  have himg_sub : LHS.image φ ⊆ RHS := by
    intro q hq
    simp only [Finset.mem_image] at hq
    rcases hq with ⟨⟨z, j, b⟩, hp, rfl⟩
    simp only [LHS, Finset.mem_biUnion, lhsFiber, Finset.mem_map, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    rcases hp with ⟨z', hz'_mem, ⟨j', b'⟩, hj'0, heq⟩
    have hz_eq : z = z' := (congrArg Prod.fst heq).symm
    have hj_eq : j = j' := (congrArg (Prod.fst ∘ Prod.snd) heq).symm
    have hb_eq : b = b' := (congrArg (Prod.snd ∘ Prod.snd) heq).symm
    subst hz_eq hj_eq hb_eq
    dsimp only at hj'0
    let w : Fin d → ℤ := Function.update z j (if b then (1 : ℤ) else -1)
    have hw_j : (w j).natAbs = 1 := by
      simp only [w, Function.update_self]
      cases b <;> rfl
    have hw_mem : w ∈ discreteEuclidSphere d (m + 1) := by
      rw [mem_discreteEuclidSphere_iff] at hz'_mem ⊢
      have herase_w := Finset.add_sum_erase Finset.univ (fun i : Fin d => (w i).natAbs ^ 2)
        (Finset.mem_univ j)
      have herase_z := Finset.add_sum_erase Finset.univ (fun i : Fin d => (z i).natAbs ^ 2)
        (Finset.mem_univ j)
      have hrest :
          (∑ i ∈ Finset.univ.erase j, (w i).natAbs ^ 2) =
            ∑ i ∈ Finset.univ.erase j, (z i).natAbs ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [w, Function.update_of_ne hij]
      have hz_j_sq : (z j).natAbs ^ 2 = 0 := by simp [hj'0]
      have hw_j_sq : (w j).natAbs ^ 2 = 1 := by simp [hw_j]
      omega
    simp only [RHS, Finset.mem_biUnion, rhsFiber, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, φ]
    exact ⟨w, hw_mem, j, hw_j, rfl⟩
  calc 2 * (d - m) * (discreteEuclidSphere d m).card
      ≤ LHS.card := hlhs_card_ge
    _ = (LHS.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ RHS.card := Finset.card_le_card himg_sub
    _ ≤ (m + 1) * (discreteEuclidSphere d (m + 1)).card := hrhs_card_le

/-- Real-valued bipartite shell-jump inequality for `0 ≤ m ≤ d`:
`2 * (d - m) * |S_m^d| ≤ (m + 1) * |S_{m+1}^d|`. -/
theorem bipartite_shell_jump_real {d m : ℕ} (hm : m ≤ d) :
    2 * ((d : ℝ) - (m : ℝ)) * ((discreteEuclidSphere d m).card : ℝ) ≤
      ((m : ℝ) + 1) * ((discreteEuclidSphere d (m + 1)).card : ℝ) := by
  have hnat := bipartite_shell_jump_nat d m
  have hcast : ((2 * (d - m) * (discreteEuclidSphere d m).card : ℕ) : ℝ) ≤
      (((m + 1) * (discreteEuclidSphere d (m + 1)).card : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hm] at hcast
  exact hcast

/-- Decomposition of `B_k^d` into disjoint Euclidean shells `S_0^d, …, S_k^d`. -/
theorem card_discreteEuclidBall_eq_sum_spheres (d k : ℕ) :
    (discreteEuclidBall d k).card = ∑ m ∈ Finset.Iic k, (discreteEuclidSphere d m).card := by
  have hdisj : (Finset.Iic k : Set ℕ).PairwiseDisjoint (discreteEuclidSphere d) := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
    rw [mem_discreteEuclidSphere_iff] at hz₁ hz₂
    exact hne (hz₁.symm.trans hz₂)
  have hbi : (Finset.Iic k).biUnion (discreteEuclidSphere d) = discreteEuclidBall d k := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_Iic, mem_discreteEuclidSphere_iff,
      mem_discreteEuclidBall_iff]
    exact ⟨fun ⟨m, hmk, hzm⟩ => hzm ▸ hmk, fun hzk => ⟨_, hzk, rfl⟩⟩
  rw [← hbi, Finset.card_biUnion hdisj]

/-- **Cumulative Sub-Mesoscopic Ball-Jump Lower Bound:**
Whenever `3 * k + 1 < 2 * d` (`k < (2d - 1) / 3`),
`2 * (d - k) * |B_k^d| < (k + 1) * |B_{k+1}^d|` (and in particular `4 * |B_k^d| < |B_{k+1}^d|`
whenever `3 * (k + 1) ≤ d`). -/
theorem cumulative_discreteEuclidBall_jump_gt {d k : ℕ} (hk : 3 * k + 1 < 2 * d) :
    2 * ((d : ℝ) - (k : ℝ)) * ((discreteEuclidBall d k).card : ℝ) <
        ((k : ℝ) + 1) * ((discreteEuclidBall d (k + 1)).card : ℝ) ∧
      (3 * (k + 1) ≤ d →
        4 * (discreteEuclidBall d k).card < (discreteEuclidBall d (k + 1)).card) := by
  have hkd : k ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set ρ : ℝ := 2 * ((d : ℝ) - (k : ℝ)) / ((k : ℝ) + 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hρ_sub_one : ρ - 1 = (2 * (d : ℝ) - 3 * (k : ℝ) - 1) / ((k : ℝ) + 1) := by
    simp only [ρ]
    field_simp [hk1_pos.ne']
    ring
  have hρ_gt1 : 0 < ρ - 1 := by
    rw [hρ_sub_one]
    have hnum : 0 < 2 * (d : ℝ) - 3 * (k : ℝ) - 1 := by
      have : (3 * k + 1 : ℝ) < (2 * d : ℝ) := by exact_mod_cast hk
      linarith
    exact div_pos hnum hk1_pos
  have hind : ∀ j : ℕ, j ≤ k →
      (ρ - 1) * (∑ m ∈ Finset.Iic j, ((discreteEuclidSphere d m).card : ℝ)) <
        ((discreteEuclidSphere d (j + 1)).card : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Finset.Iic_zero, Finset.sum_singleton, card_discreteEuclidSphere_zero,
        Nat.cast_one, mul_one, zero_add, card_discreteEuclidSphere_one, Nat.cast_mul,
        Nat.cast_ofNat]
      rw [hρ_sub_one, div_lt_iff₀ hk1_pos]
      have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    | succ n ih =>
      have hn_le : n ≤ k := by omega
      have hstep := ih hn_le
      have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext m
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Iic n := by simp
      rw [hIic, Finset.sum_insert hnotmem, mul_add]
      have hsum_lt :
          (ρ - 1) * ((discreteEuclidSphere d (n + 1)).card : ℝ) +
              (ρ - 1) * (∑ m ∈ Finset.Iic n, ((discreteEuclidSphere d m).card : ℝ)) <
            ρ * ((discreteEuclidSphere d (n + 1)).card : ℝ) := by
        linarith
      have hρ_le_step :
          ρ * ((discreteEuclidSphere d (n + 1)).card : ℝ) ≤
            ((discreteEuclidSphere d (n + 2)).card : ℝ) := by
        have hn1_d : n + 1 ≤ d := by omega
        have hbj :
            2 * ((d : ℝ) - ((n + 1 : ℕ) : ℝ)) * ((discreteEuclidSphere d (n + 1)).card : ℝ) ≤
              (((n + 1 : ℕ) : ℝ) + 1) * ((discreteEuclidSphere d (n + 2)).card : ℝ) :=
          bipartite_shell_jump_real hn1_d
        have hn2_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
        have hrat_le : ρ ≤ 2 * ((d : ℝ) - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1) := by
          simp only [ρ]
          rw [div_le_div_iff₀ hk1_pos hn2_pos]
          push_cast
          have hnk : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have hbj_div :
            (2 * ((d : ℝ) - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1)) *
                ((discreteEuclidSphere d (n + 1)).card : ℝ) ≤
              ((discreteEuclidSphere d (n + 2)).card : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn2_pos]
          linarith [hbj]
        exact le_trans
          (mul_le_mul_of_nonneg_right hrat_le (Nat.cast_nonneg _)) hbj_div
      exact lt_of_lt_of_le hsum_lt hρ_le_step
  have hmain_k := hind k le_rfl
  have hball_k : ((discreteEuclidBall d k).card : ℝ) =
      ∑ m ∈ Finset.Iic k, ((discreteEuclidSphere d m).card : ℝ) := by
    rw [card_discreteEuclidBall_eq_sum_spheres]
    push_cast
    rfl
  have hball_succ :
      ((discreteEuclidBall d (k + 1)).card : ℝ) =
        ((discreteEuclidBall d k).card : ℝ) + ((discreteEuclidSphere d (k + 1)).card : ℝ) := by
    rw [card_discreteEuclidBall_eq_sum_spheres d (k + 1), hball_k]
    have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
      ext m; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp)]
    push_cast
    ring
  rw [← hball_k] at hmain_k
  have hρ_mul : ρ * ((discreteEuclidBall d k).card : ℝ) <
      ((discreteEuclidBall d (k + 1)).card : ℝ) := by linarith
  have hpart1 :
      2 * ((d : ℝ) - (k : ℝ)) * ((discreteEuclidBall d k).card : ℝ) <
        ((k : ℝ) + 1) * ((discreteEuclidBall d (k + 1)).card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hρ_mul hk1_pos
    have hlhs : ((k : ℝ) + 1) * (ρ * ((discreteEuclidBall d k).card : ℝ)) =
        2 * ((d : ℝ) - (k : ℝ)) * ((discreteEuclidBall d k).card : ℝ) := by
      simp only [ρ]
      field_simp [hk1_pos.ne']
    linarith
  refine ⟨hpart1, fun hk3 => ?_⟩
  have h4_le : 4 * ((k : ℝ) + 1) ≤ 2 * ((d : ℝ) - (k : ℝ)) := by
    have h3_r : 3 * ((k : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hk3
    linarith
  have hc_pos : (0 : ℝ) < (discreteEuclidBall d k).card := by
    exact_mod_cast card_discreteEuclidBall_pos d k
  have h4_lt_real :
      4 * ((discreteEuclidBall d k).card : ℝ) < ((discreteEuclidBall d (k + 1)).card : ℝ) := by
    have h1 : 4 * ((k : ℝ) + 1) * ((discreteEuclidBall d k).card : ℝ) ≤
        2 * ((d : ℝ) - (k : ℝ)) * ((discreteEuclidBall d k).card : ℝ) :=
      mul_le_mul_of_nonneg_right h4_le hc_pos.le
    nlinarith
  exact_mod_cast h4_lt_real

/-- **Exact `B_1^d` Minkowski Sum Inclusion (`B_{k+1}^d ⊆ B_k^d + B_1^d`):**
Every `w ∈ B_{k+1}^d` decomposes as `w = z + e` with `z ∈ B_k^d` and `e ∈ B_1^d`. -/
theorem discreteEuclidBall_succ_subset_minkowski_sum (d k : ℕ) :
    ∀ w ∈ discreteEuclidBall d (k + 1),
      ∃ z ∈ discreteEuclidBall d k, ∃ e ∈ discreteEuclidBall d 1, w = z + e := by
  intro w hw
  rw [mem_discreteEuclidBall_iff] at hw
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨0, zero_mem_discreteEuclidBall d k, 0, zero_mem_discreteEuclidBall d 1, by simp⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, w j₀ ≠ 0 := Function.ne_iff.mp hw0
    let sgn : ℤ := if 0 < w j₀ then 1 else -1
    let e : Fin d → ℤ := Function.update 0 j₀ sgn
    let z : Fin d → ℤ := w - e
    have he_mem : e ∈ discreteEuclidBall d 1 := by
      rw [mem_discreteEuclidBall_iff]
      have hite : ∀ i : Fin d, (e i).natAbs ^ 2 = if i = j₀ then 1 else 0 := by
        intro i
        by_cases hi : i = j₀
        · subst hi
          simp only [e, sgn, Function.update_self, ↓reduceIte]
          split_ifs <;> rfl
        · simp [e, hi]
      simp_rw [hite]
      simp
    have hz_mem : z ∈ discreteEuclidBall d k := by
      rw [mem_discreteEuclidBall_iff]
      have herase_w := Finset.add_sum_erase Finset.univ (fun i : Fin d => (w i).natAbs ^ 2)
        (Finset.mem_univ j₀)
      have herase_z := Finset.add_sum_erase Finset.univ (fun i : Fin d => (z i).natAbs ^ 2)
        (Finset.mem_univ j₀)
      have hrest :
          (∑ i ∈ Finset.univ.erase j₀, (z i).natAbs ^ 2) =
            ∑ i ∈ Finset.univ.erase j₀, (w i).natAbs ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        simp [z, e, Function.update_of_ne hij]
      have hj₀_drop : (z j₀).natAbs ^ 2 + 1 ≤ (w j₀).natAbs ^ 2 := by
        have hzj : z j₀ = w j₀ - sgn := by simp [z, e]
        by_cases hpos : 0 < w j₀
        · have hs : sgn = 1 := by simp [sgn, hpos]
          rw [hzj, hs]
          have hz_abs : (w j₀ - 1).natAbs = (w j₀).natAbs - 1 := by omega
          have hw1 : 1 ≤ (w j₀).natAbs := by omega
          rw [hz_abs]
          zify [hw1]
          nlinarith
        · have hs : sgn = -1 := by simp [sgn, hpos]
          rw [hzj, hs]
          have hz_abs : (w j₀ - (-1)).natAbs = (w j₀).natAbs - 1 := by omega
          have hw1 : 1 ≤ (w j₀).natAbs := by omega
          rw [hz_abs]
          zify [hw1]
          nlinarith
      omega
    exact ⟨z, hz_mem, e, he_mem, by simp [z]⟩

end DiscreteLatticeBounds
