import HallConjecture
import StandardTime
import RiccatiHitBound
import RiccatiScales
import RiccatiOptimality

/-!
# Disproof of the high-dimensional Hall projection conjecture for harmonic measure

P. M. Knopf, *A variant of Hall's lemma and maximal functions on the unit n-sphere*,
Ark. Mat. 24 (1986), 103–118, proves on pp. 105–106 that for a closed set `E` inside the open
unit ball of `ℝⁿ` (`n ≥ 2`) whose complement in the ball is connected and all of whose
boundary points are regular,

  `ω_E(0) ≥ (c/√n) · |E*| / ω_{n-1}`,

where `ω_E` is the harmonic function in the ball minus `E` with boundary values `1` on `E` and
`0` on the unit sphere, and `E*` is the radial projection of `E` on the sphere.  On p. 104, Knopf posed
the high-dimensional Hall projection conjecture for harmonic measure, asking whether the factor
`1/√n` can be removed.

The theorems of this file state, using only notions defined in Mathlib, that it cannot:

* `hall_projection_counterexample_riccati`: the sharpened Sznitman-filtration Riccati counterexample in
  one statement.  In **every** dimension `d ≥ 2^96` there are one compact set `E` satisfying
  all perforated-ball regularity and connectivity hypotheses, its unique Dirichlet solution `u`, and one Brownian motion `X`,
  such that the normalized surface area of the radial projection of `E` is `1`,
  `u 0 ≤ 1955 / 2048 < 1`, `u 0 ≤ 152 * log(log d) / log d`, and `u 0` is the probability
  that `X` visits `E` before leaving the open unit ball.
* `quantitative_every_dimension_riccati`: for every `n ≥ 1` and every
  `d ≥ 2^18 * (64 * n)^(12 * n + 1)` there is such a set (together with its Brownian hitting
  representation) satisfying `u 0 ≤ (4 / (n + 4)) * (1 + 9 / (16 * n))^n + 5 / (2048 * n)`.
* `riccati_variational_optimality`: variational lower bound proving that for any finite-cushion
  cap-tree survival recursion `q_0 = 1`, `q_{k+1} = 2 p_{n-1-k} q_k - p_{n-1-k}^2 q_k^2` with
  `p_j ≥ 1/2 + c_0 / K_j` and `log d ≥ c_1 ∑_{j < n} log(K_j / (2 c_0))`, achieving
  `q_n = δ ∈ (0, 1/4]` forces `log d ≥ (3 c_1 / (16 δ)) log(1 / (4 δ))` (so `Θ(log(log d) / log d)`
  is optimal across all variable scale profiles `(K_0, ..., K_{n-1})`).
* `hall_projection_counterexample`: the union-bound counterexample in every dimension `d ≥ 2^228`,
  giving `u 0 ≤ 37/40` and `u 0 ≤ 5 √(40 log 2) / √(log d) ≤ 27 / √(log d)`.
* `hall_projection_conjecture_fails_all_large_dimensions`, `quantitative_every_dimension`,
  `hitting_probability_all_large_dimensions`, `hall_projection_conjecture_fails`, `quantitative`,
  `hitting_probability_small`, `normalized_projection_area_eq_one`, `harmonicOnNhd_iff`:
  accompanying headline statements and corollaries.

Every statement below uses exclusively definitions from Mathlib and the Lean core libraries.
-/

noncomputable section
open Set Metric Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal

namespace HallProjectionConjecture

open HallGrid HallBrownian

section Construction
-- `ExtraDimensions` is a parameter of the construction, not a global instance.
set_option linter.concreteInstances false
variable [ExtraDimensions]

/-- The obstacle has empty interior in the strongest useful sense: the perforated ball is dense
in the closed ball.  Each obstacle point lies on one of finitely many spheres, so a slight
radial contraction of any point of the closed ball avoids the obstacle. -/
private theorem closure_domain (n : ℕ) :
    closure (gridDomain n) = closedBall (0 : Vec (dimension n)) 1 := by
  apply Subset.antisymm
  · exact closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  · intro x hx
    let R : Set ℝ := (fun k => shellRadius n k) '' {k | isIndex (mesh n) k}
    have Rfin : R.Finite := (finite_indices (dimension n) (mesh n)).image _
    have norms : ∀ y ∈ gridObstacle n, ‖y‖ ∈ R := by
      rintro y ⟨k, hk, θ, hθ, _, rfl⟩
      have pos : 0 < shellRadius n k := by linarith [(radius_bounds hk).1]
      exact ⟨k, hk, by simp [norm_smul, abs_of_pos pos, hθ]⟩
    by_cases x0 : x = 0
    · subst x0
      exact subset_closure (source_domain n).2.2.1
    have xn : 0 < ‖x‖ := norm_pos_iff.mpr x0
    have x1 : ‖x‖ ≤ 1 := by simpa using hx
    let S : Set ℝ := (fun t : ℝ => t * ‖x‖) ⁻¹' R
    have Sfin : S.Finite := Rfin.preimage (fun a _ b _ h => mul_right_cancel₀ xn.ne' h)
    have ev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ (S \ {1})ᶜ :=
      nhdsWithin_le_nhds ((Sfin.subset sdiff_subset).isClosed.compl_mem_nhds (by simp))
    have ev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
    have tend : Tendsto (fun t : ℝ => t • x) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t • x) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto tend
    filter_upwards [ev1, ev2] with t h1 h2
    have tn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2.1]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, tn]
      nlinarith [mul_nonneg h2.1.le (sub_nonneg.mpr x1), h2.2]
    · intro hE
      apply h1
      refine ⟨?_, ?_⟩
      · change t * ‖x‖ ∈ R
        rw [← tn]
        exact norms _ hE
      · exact h2.2.ne

/-- The boundary of the perforated ball is exactly the obstacle together with the unit sphere. -/
private theorem frontier_domain (n : ℕ) :
    frontier (gridDomain n) = gridObstacle n ∪ sphere (0 : Vec (dimension n)) 1 := by
  obtain ⟨_, op, _, band⟩ := source_domain n
  rw [← closure_sdiff_interior, closure_domain, op.interior_eq]
  ext y
  constructor
  · rintro ⟨le, h⟩
    have le' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp le
    rcases le'.lt_or_eq with lt | eq
    · left
      by_contra hE
      exact h ⟨mem_ball_zero_iff.mpr lt, hE⟩
    · right
      exact mem_sphere_zero_iff_norm.mpr eq
  · rintro (hE | hS)
    · have small : ‖y‖ < 3 / 4 := (band hE).2
      exact ⟨mem_closedBall_zero_iff.mpr (by linarith), fun h => h.2 hE⟩
    · have eq : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hS
      exact ⟨mem_closedBall_zero_iff.mpr eq.le,
        fun h => absurd (mem_ball_zero_iff.mp h.1) (by rw [eq]; exact lt_irrefl 1)⟩

/-- Perforated-ball geometry, full radial projection, strict subharmonic barriers, and unique Dirichlet solution (cf. Knopf 1986, p. 105). -/
private def HallGridData (d : ℕ) (E D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsCompact E ∧
  (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
  D = ball 0 1 \ E ∧
  IsOpen D ∧
  (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
  IsPathConnected D ∧
  closure D = closedBall 0 1 ∧
  frontier D = E ∪ sphere 0 1 ∧
  (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
  (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
      Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
        closure U ⊆ D ∩ ball p r →
        ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) → HarmonicOnNhd g U →
          (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
  ContinuousOn u (closure D) ∧
  HarmonicOnNhd u D ∧
  (∀ x ∈ E, u x = 1) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
  (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
    (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
    EqOn v u (closure D))

/-- The value at the centre as a Brownian hitting probability. -/
private def BrownianValue (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) (value : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure P ∧
    (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
    iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
    (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
    P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = value

private theorem core (n : ℕ) : ∀ d : ℕ, d = dimension n →
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      HallGridData d E D u ∧ BrownianValue d E (u 0) ∧ u 0 = wienerHit n := by
  rintro d rfl
  obtain ⟨_, op, origin, band⟩ := source_domain n
  obtain ⟨uc, harm, onE, onS⟩ := harmonicMeasure_solution n
  have pos : 0 < dimension n := dimension_pos n
  have value : harmonicMeasure n 0 = wienerHit n :=
    dirichlet_value n _ (harmonicMeasure_solution n)
  refine ⟨gridObstacle n, gridDomain n, harmonicMeasure n, ?_, ?_, value⟩
  · refine ⟨obstacle_isCompact .., fun x hx => band hx, rfl, op, origin,
      punctured_ball_pathConnected n, closure_domain n, frontier_domain n, ?_,
      fun p hp => original_barrier_hypothesis n p hp, uc, harm, onE, onS, ?_⟩
    · intro θ hθ
      have mem : θ ∈ NormedSpace.normalize '' gridObstacle n := by
        rw [constructed_full_projection]
        exact hθ
      obtain ⟨x, hx, rfl⟩ := mem
      exact ⟨x, hx, rfl⟩
    · intro v vc vh vE vS
      exact harmonicMeasure_unique n ⟨vc, vh, vE, vS⟩
  · refine ⟨WienerSamples (dimension n), inferInstance, wienerProduct (dimension n),
      standardPath (dimension n), inferInstance, (standard_coordinates pos).1,
      (standard_coordinates pos).2, ?_, ?_⟩
    · intro ω
      exact (continuous_wienerPath (dimension n) ω).comp (continuous_const.mul continuous_id)
    · rw [value]
      exact standard_hit_probability n

end Construction

/-! ## Every dimension above the base dimension of depth `n` (union-bound & Riccati regimes) -/

private theorem every_dimension (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
    (hd : 2 ^ (40 * n ^ 2 + 162 * n + 26) ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      HallGridData d E D u ∧ BrownianValue d E (u 0) ∧
      u 0 ≤ 4 / ((n : ℝ) + 4) + 1 / 2 ^ (n + 2) ∧
      (d < 2 ^ (40 * (n + 1) ^ 2 + 162 * (n + 1) + 26) →
        u 0 ≤ 5 * Real.sqrt (40 * Real.log 2) / Real.sqrt (Real.log (d : ℝ))) := by
  let _ : ExtraDimensions := { extra := d - 2 ^ (40 * n ^ 2 + 162 * n + 26), riccati := false }
  have eq : d = dimension n := by
    rw [dimension_def rfl]
    exact (Nat.add_sub_cancel' hd).symm
  obtain ⟨E, D, u, data, brownian, value⟩ := core n d eq
  refine ⟨E, D, u, data, brownian, ?_, ?_⟩
  · rw [value]
    exact (killed_ball_hit rfl n hn).trans
      (add_le_add (HallCaps.tree_survival_bound n).2 le_rfl)
  · intro upper
    have upper' : dimension n < 2 ^ (40 * (n + 1) ^ 2 + 162 * (n + 1) + 26) := by
      rw [← eq]
      exact upper
    have rate := wiener_log_bound rfl n hn upper'
    rw [← eq] at rate
    rw [value]
    exact rate

private theorem every_dimension_riccati (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
    (hd : 2 ^ 18 * (64 * n) ^ (12 * n + 1) ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      HallGridData d E D u ∧ BrownianValue d E (u 0) ∧
      u 0 ≤ HallTree.riccatiSurvival (1 / 2 + 9 / (32 * (n : ℝ))) n +
        5 / (2048 * (n : ℝ)) ∧
      u 0 ≤ (4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n +
        5 / (2048 * (n : ℝ)) := by
  let _ : ExtraDimensions := { extra := d - 2 ^ 18 * (64 * n) ^ (12 * n + 1), riccati := true }
  have eq : d = dimension n := by
    rw [dimension_def_riccati rfl hn]
    exact (Nat.add_sub_cancel' hd).symm
  obtain ⟨E, D, u, data, brownian, value⟩ := core n d eq
  obtain ⟨hric_exact, hric_closed⟩ := killed_ball_hit_riccati rfl n hn
  refine ⟨E, D, u, data, brownian, ?_, ?_⟩
  · rw [value]; exact hric_exact
  · rw [value]; exact hric_closed

private theorem base_dimension (c : ℝ) (hc : 0 < c) :
    ∃ (d : ℕ) (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      2 ≤ d ∧ HallGridData d E D u ∧ BrownianValue d E (u 0) ∧ u 0 < c := by
  let _ : ExtraDimensions := { extra := 0, riccati := false }
  obtain ⟨n, _, _, small⟩ := wiener_small_full_projection rfl c hc
  obtain ⟨E, D, u, data, brownian, value⟩ := core n _ rfl
  refine ⟨_, E, D, u, one_lt_dimension n, data, brownian, ?_⟩
  rw [value]
  exact small

/-! ## Headline Theorems -/

/-- Mathlib's harmonicity, unfolded: twice continuously differentiable near each point of `D`,
with Laplacian vanishing near each point of `D`. -/
theorem harmonicOnNhd_iff {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    HarmonicOnNhd u D ↔ ∀ x ∈ D, ContDiffAt ℝ 2 u x ∧ ∀ᶠ y in 𝓝 x, Laplacian.laplacian u y = 0 :=
  Iff.rfl

/-- **The high-dimensional Hall projection conjecture for harmonic measure (posed in Knopf, Ark. Mat. 24 (1986), p. 104) is false.** -/
theorem hall_projection_conjecture_fails (c : ℝ) (hc : 0 < c) :
    ∃ (d : ℕ) (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      2 ≤ d ∧
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      u 0 < c := by
  obtain ⟨d, E, D, u, two, data, _, below⟩ := base_dimension c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  exact ⟨d, E, D, u, two, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, below⟩

/-- **Quantitative form in the constructed union-bound dimensions `d_n = 2^(40n² + 162n + 26)`.** -/
theorem quantitative (n : ℕ) (hn : 1 ≤ n) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26)))))
      (u : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))) → ℝ),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26)))) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))), ‖θ‖ = 1 →
        ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))) → ℝ),
          0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26)))), IsOpen U →
            IsCompact (closure U) → closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))) → ℝ,
              ContinuousOn g (closure U) → HarmonicOnNhd g U →
              (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))) → ℝ,
        ContinuousOn v (closure D) → HarmonicOnNhd v D → (∀ x ∈ E, v x = 1) →
        (∀ x : EuclideanSpace ℝ (Fin (2 ^ (40 * n ^ 2 + 162 * n + 26))), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      u 0 ≤ 4 / ((n : ℝ) + 4) + 1 / 2 ^ (n + 2) ∧
      u 0 ≤ 5 * Real.sqrt (228 * Real.log 2) /
        Real.sqrt (Real.log ((2 ^ (40 * n ^ 2 + 162 * n + 26) : ℕ) : ℝ)) := by
  obtain ⟨E, D, u, data, _, bound, logBound⟩ :=
    every_dimension n hn (2 ^ (40 * n ^ 2 + 162 * n + 26)) le_rfl
  have next : 2 ^ (40 * n ^ 2 + 162 * n + 26) < 2 ^ (40 * (n + 1) ^ 2 + 162 * (n + 1) + 26) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith only [Nat.zero_le n])
  have old := (logBound next).trans
    (div_le_div_of_nonneg_right HallScales.old_constant (Real.sqrt_nonneg _))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  exact ⟨E, D, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, bound, old⟩

/-- **Brownian hitting probability form per `c > 0`.** -/
theorem hitting_probability_small (c : ℝ) (hc : 0 < c) :
    ∃ (d : ℕ) (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      2 ≤ d ∧
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      IsProbabilityMeasure P ∧
      (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
      iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
      P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = u 0 ∧
      u 0 < c := by
  obtain ⟨d, E, D, u, two, data, ⟨Ω, mΩ, P, X, prob, brownian, indep, cont, hit⟩, below⟩ :=
    base_dimension c hc
  obtain ⟨h1, h2, h3, _, _, _, _, _, h9, _, h11, h12, h13, h14, _⟩ := data
  exact ⟨d, E, D, u, Ω, mΩ, P, X, two, h1, h2, h3, h9, h11, h12, h13, h14,
    prob, brownian, indep, cont, hit, below⟩

/-- **Every dimension above the union-bound base dimension `2^(40n² + 162n + 26)`.** -/
theorem quantitative_every_dimension (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
    (hd : 2 ^ (40 * n ^ 2 + 162 * n + 26) ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      u 0 ≤ 4 / ((n : ℝ) + 4) + 1 / 2 ^ (n + 2) := by
  obtain ⟨E, D, u, data, _, bound, _⟩ := every_dimension n hn d hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  exact ⟨E, D, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, bound⟩

/-- **The high-dimensional Hall projection conjecture fails in every dimension `d ≥ 2^228`, with rate `27 / √(log d)`.** -/
theorem hall_projection_conjecture_fails_all_large_dimensions (d : ℕ) (hd : 2 ^ 228 ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      u 0 ≤ 37 / 40 ∧
      u 0 ≤ 5 * Real.sqrt (40 * Real.log 2) / Real.sqrt (Real.log (d : ℝ)) ∧
      u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) := by
  obtain ⟨n, hn, lower, upper⟩ := HallScales.exists_depth hd
  obtain ⟨E, D, u, data, _, bound, logBound⟩ := every_dimension n hn d lower
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  have rate := logBound upper
  have clean : u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) :=
    rate.trans (div_le_div_of_nonneg_right HallScales.rate_constant (Real.sqrt_nonneg _))
  have first : u 0 ≤ 37 / 40 := by
    refine bound.trans ?_
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a : 4 / ((n : ℝ) + 4) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [nr]
    have b : 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 8 := by
      have eight : (8 : ℝ) ≤ 2 ^ (n + 2) :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) eight
    linarith only [a, b]
  exact ⟨E, D, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, first,
    rate, clean⟩

/-- **Brownian hitting probability form in every dimension `d ≥ 2^228`.** -/
theorem hitting_probability_all_large_dimensions (d : ℕ) (hd : 2 ^ 228 ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      IsProbabilityMeasure P ∧
      (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
      iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
      P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = u 0 ∧
      u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) := by
  obtain ⟨n, hn, lower, upper⟩ := HallScales.exists_depth hd
  obtain ⟨E, D, u, data, ⟨Ω, mΩ, P, X, prob, brownian, indep, cont, hit⟩, _, logBound⟩ :=
    every_dimension n hn d lower
  obtain ⟨h1, h2, h3, _, _, _, _, _, h9, _, h11, h12, h13, h14, _⟩ := data
  have clean : u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) :=
    (logBound upper).trans
      (div_le_div_of_nonneg_right HallScales.rate_constant (Real.sqrt_nonneg _))
  exact ⟨E, D, u, Ω, mΩ, P, X, h1, h2, h3, h9, h11, h12, h13, h14,
    prob, brownian, indep, cont, hit, clean⟩

/-- **Normalized surface area of full radial projection equals `1`.** -/
theorem normalized_projection_area_eq_one {d : ℕ} (hd : 2 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin d)))
    (full : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real
        {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ∃ x ∈ E, ‖x‖⁻¹ • x = (θ : EuclideanSpace ℝ (Fin d))} /
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have all : {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∃ x ∈ E, ‖x‖⁻¹ • x = (θ : EuclideanSpace ℝ (Fin d))} = univ :=
    eq_univ_of_forall fun θ => full θ (mem_sphere_zero_iff_norm.mp θ.2)
  rw [all, ← HallPoisson.projected_at_origin]
  exact HallPoisson.projected_full_sphere

/-- **Union-bound counterexample to the high-dimensional Hall projection conjecture (`d ≥ 2^228`), in one statement.** -/
theorem hall_projection_counterexample (d : ℕ) (hd : 2 ^ 228 ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real
          {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ∃ x ∈ E, ‖x‖⁻¹ • x = (θ : EuclideanSpace ℝ (Fin d))} /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = 1 ∧
      u 0 ≤ 37 / 40 ∧
      u 0 ≤ 5 * Real.sqrt (40 * Real.log 2) / Real.sqrt (Real.log (d : ℝ)) ∧
      u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) ∧
      IsProbabilityMeasure P ∧
      (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
      iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
      P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = u 0 := by
  obtain ⟨n, hn, lower, upper⟩ := HallScales.exists_depth hd
  obtain ⟨E, D, u, data, ⟨Ω, mΩ, P, X, prob, brownian, indep, cont, hit⟩, bound, logBound⟩ :=
    every_dimension n hn d lower
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  have two : 2 ≤ d := le_trans (by norm_num) hd
  have area := normalized_projection_area_eq_one two E h9
  have rate := logBound upper
  have clean : u 0 ≤ 27 / Real.sqrt (Real.log (d : ℝ)) :=
    rate.trans (div_le_div_of_nonneg_right HallScales.rate_constant (Real.sqrt_nonneg _))
  have first : u 0 ≤ 37 / 40 := by
    refine bound.trans ?_
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a : 4 / ((n : ℝ) + 4) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [nr]
    have b : 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 8 := by
      have eight : (8 : ℝ) ≤ 2 ^ (n + 2) :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) eight
    linarith only [a, b]
  exact ⟨E, D, u, Ω, mΩ, P, X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    area, first, rate, clean, prob, brownian, indep, cont, hit⟩

/-- **Depth-`n` filtration-Riccati counterexample in every dimension
`d ≥ 2^18 · (64n)^(12n + 1)`.**

For every `n ≥ 1` and every `d ≥ 2^18 * (64 * n)^(12 * n + 1)` (`= 2^96` at `n = 1`), there
exist a compact obstacle `E ⊂ {1/2 < ‖x‖ < 3/4} ⊂ ℝᵈ`, its perforated ball `D = B(0, 1) \ E`,
its unique Dirichlet solution `u = ω_E`, and a probability space carrying a Brownian motion `X`
in `ℝᵈ` satisfying all perforated-ball regularity and connectivity hypotheses, full radial projection with normalized surface
measure `1`, `P(X visits E before leaving B(0, 1)) = u 0`, and
`u 0 ≤ (4 / (n + 4)) * (1 + 9 / (16 * n))^n + 5 / (2048 * n)`. -/
theorem quantitative_every_dimension_riccati (n : ℕ) (hn : 1 ≤ n) (d : ℕ)
    (hd : 2 ^ 18 * (64 * n) ^ (12 * n + 1) ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real
          {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ∃ x ∈ E, ‖x‖⁻¹ • x = (θ : EuclideanSpace ℝ (Fin d))} /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = 1 ∧
      u 0 ≤ (4 / ((n : ℝ) + 4)) * (1 + 9 / (16 * (n : ℝ))) ^ n + 5 / (2048 * (n : ℝ)) ∧
      IsProbabilityMeasure P ∧
      (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
      iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
      P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = u 0 := by
  obtain ⟨E, D, u, data, ⟨Ω, mΩ, P, X, prob, brownian, indep, cont, hit⟩, _, hclosed⟩ :=
    every_dimension_riccati n hn d hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  have two : 2 ≤ d := by
    have hp : 1 ≤ (64 * n) ^ (12 * n + 1) := Nat.one_le_pow _ _ (by omega)
    have hb : 2 ≤ 2 ^ 18 * (64 * n) ^ (12 * n + 1) := by nlinarith [show 2 ≤ 2 ^ 18 by norm_num]
    exact hb.trans hd
  have area := normalized_projection_area_eq_one two E h9
  exact ⟨E, D, u, Ω, mΩ, P, X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    area, hclosed, prob, brownian, indep, cont, hit⟩

/-- **Sznitman-filtration Riccati counterexample to the high-dimensional Hall projection conjecture (`d ≥ 2^96`), in one statement.**

In **every** dimension `d ≥ 2^96` (lowering `2^228` by 132 binary orders of magnitude and
improving the dimension decay from `O((log d)^(-1/2))` to `O(log(log d) / log d)`), there exist
one compact obstacle `E ⊂ {1/2 < ‖x‖ < 3/4} ⊂ ℝᵈ`, its open path-connected complement
`D = B(0, 1) \ E`, its unique Dirichlet solution `u = ω_E`, and a probability space carrying a
standard `d`-dimensional Brownian motion `X` such that:
* all boundary points of `E ∪ ∂B(0, 1)` admit strict subharmonic barriers;
* the radial projection of `E` covers the entire unit sphere (`ω_{E*}(0) = 1`);
* `P(X visits E before leaving B(0, 1)) = u 0`;
* `u 0 ≤ 1955 / 2048` (`< 1`) and `u 0 ≤ 152 * log(log d) / log d`. -/
theorem hall_projection_counterexample_riccati (d : ℕ) (hd : 2 ^ 96 ≤ d) :
    ∃ (E D : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsCompact E ∧
      (∀ x ∈ E, 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 4) ∧
      D = ball 0 1 \ E ∧
      IsOpen D ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ D ∧
      IsPathConnected D ∧
      closure D = closedBall 0 1 ∧
      frontier D = E ∪ sphere 0 1 ∧
      (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ∃ x ∈ E, ‖x‖⁻¹ • x = θ) ∧
      (∀ p : EuclideanSpace ℝ (Fin d), p ∈ E ∨ ‖p‖ = 1 →
        ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r ∧ Continuous w ∧ w p = 0 ∧
          Tendsto w (𝓝[D ∩ ball p r] p) (𝓝 0) ∧
          (∀ δ : ℝ, 0 < δ → ∃ m : ℝ, m < 0 ∧ ∀ x ∈ D ∩ ball p r, δ ≤ dist x p → w x ≤ m) ∧
          ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → IsCompact (closure U) →
            closure U ⊆ D ∩ ball p r →
            ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure U) →
              HarmonicOnNhd g U → (∀ y ∈ frontier U, w y ≤ g y) → ∀ y ∈ U, w y ≤ g y) ∧
      ContinuousOn u (closure D) ∧
      HarmonicOnNhd u D ∧
      (∀ x ∈ E, u x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → u x = 0) ∧
      (∀ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (closure D) → HarmonicOnNhd v D →
        (∀ x ∈ E, v x = 1) → (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → v x = 0) →
        EqOn v u (closure D)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real
          {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ∃ x ∈ E, ‖x‖⁻¹ • x = (θ : EuclideanSpace ℝ (Fin d))} /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ = 1 ∧
      u 0 ≤ 1955 / 2048 ∧
      u 0 ≤ 152 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) ∧
      IsProbabilityMeasure P ∧
      (∀ j : Fin d, IsBrownianReal (fun t ω => X t ω j) P) ∧
      iIndepFun (fun (j : Fin d) (ω : Ω) (t : ℝ≥0) => X t ω j) P ∧
      (∀ ω : Ω, Continuous fun t : ℝ≥0 => X t ω) ∧
      P.real {ω | ∃ t : ℝ≥0, X t ω ∈ E ∧ ∀ s ≤ t, ‖X s ω‖ < 1} = u 0 := by
  obtain ⟨n, hn, lower, upper⟩ := HallScales.exists_depth_riccati hd
  obtain ⟨E, D, u, data, ⟨Ω, mΩ, P, X, prob, brownian, indep, cont, hit⟩, hexact, hclosed⟩ :=
    every_dimension_riccati n hn d lower
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := data
  have two : 2 ≤ d := le_trans (by norm_num) hd
  have area := normalized_projection_area_eq_one two E h9
  have sub_one : u 0 ≤ 1955 / 2048 :=
    hexact.trans (HallScales.riccati_bound_le_1955_div_2048 hn)
  have rate : u 0 ≤ 152 * Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) :=
    hclosed.trans (HallScales.riccati_log_log_bound hn hd lower upper)
  exact ⟨E, D, u, Ω, mΩ, P, X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    area, sub_one, rate, prob, brownian, indep, cont, hit⟩

/-- **Variational Optimality of `Θ(log(log d) / log d)` for Finite-Cushion Cap-Tree Recursions.**

For any choice of level parameters `K_0, ..., K_{n-1}` (`K_j ≥ 4 c_0`, `c_0 > 0`) and biased
survival sequence `q_0 = 1`, `q_{k+1} = 2 p_{n-1-k} q_k - p_{n-1-k}^2 q_k^2` with
`1/2 + c_0 / K_j ≤ p_j ≤ 1` and dimension cost `c_1 ∑_{j < n} log(K_j / (2 c_0)) ≤ log d`
(`c_1 > 0`), whenever `q_n = δ ∈ (0, 1/4]`, one necessarily has
`log d ≥ (3 c_1 / (16 δ)) log(1 / (4 δ))`. -/
theorem riccati_variational_optimality {n : ℕ} {c₀ c₁ d δ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (K p q : ℕ → ℝ)
    (hq0 : q 0 = 1)
    (hq_step : ∀ k < n, q (k + 1) = 2 * p (n - 1 - k) * q k - (p (n - 1 - k)) ^ 2 * (q k) ^ 2)
    (hK : ∀ j < n, 4 * c₀ ≤ K j)
    (hp_lo : ∀ j < n, 1 / 2 + c₀ / K j ≤ p j)
    (hp_hi : ∀ j < n, p j ≤ 1)
    (hdim : c₁ * (∑ j ∈ Finset.range n, Real.log (K j / (2 * c₀))) ≤ Real.log d)
    (hδ_eq : q n = δ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    (3 * c₁ / (16 * δ)) * Real.log (1 / (4 * δ)) ≤ Real.log d :=
  HallScales.riccati_variational_optimality hc₀ hc₁ K p q hq0 hq_step hK hp_lo hp_hi hdim
    hδ_eq hδ_pos hδ_le

end HallProjectionConjecture
