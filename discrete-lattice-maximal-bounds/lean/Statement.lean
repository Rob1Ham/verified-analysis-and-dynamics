import DiscreteLatticeBounds.DiscreteCrossPolytopeResolvent
import DiscreteLatticeBounds.DiscreteLatticeBalls
import DiscreteLatticeBounds.ShellJumpAndMicrodoubling

/-!
# Headline Statements: Discrete Lattice Maximal Bounds, Cross-Polytope Resolvents, and Shell Jumps

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Summary of Main Theorems (Aligned with White-Paper Numbering)

Ten of the fifteen headline theorems below (`1.1(a)–(c)`, `1.2(a)`, `1.3(a)–(c)`, `1.4(a)–(c)`)
are proved unconditionally from first principles; the remaining five synthesis and transference
theorems (`1.2(b)–(e)` and `1.3(d)`) take external analytic bounds (`p / (p - 1)` symmetric Markov
semigroup maximal inequality, `C_*` Delannoy saddle constant, `C_cont` and `C_lac` continuous
`ℓ₁^d` weak-`(1, 1)` constants, and `C_heat` and `c_bessel` discrete Bessel-heat constants) as
explicit pure-Mathlib4 hypotheses in their signatures, with the unconditional conjuncts of
`1.2(b)` and `1.2(d)` scoped outside those hypotheses so `.1` and `.2.1` project unconditionally.

1. **Theorem 1.1 — Tensor-Product Discrete Resolvents, Delannoy Saddle Duality, & Volume Sandwich
   (*Unconditional*):**
   * `resolvent_pde_factorization_and_normalization` (`Theorem 1.1(a)`): Exact 1D discrete resolvent
     equation `(I - τ Δ_ℤ) G_τ = δ_0` (`τ = r / (1 - r)²`), `d`-fold `ℓ₁^d` sphere factorization
     `G_τ^{⊗d}(x) = ((1 - r)/(1 + r))^d r^{‖x‖₁}`, unit `ℓ¹(ℤ^d)` normalization, and scalar
     Laplace-mixture identity.
   * `delannoy_symmetry_and_saddle_duality` (`Theorem 1.1(b)`): Exact Delannoy symmetry
     `D(d, R) = D(R, d)`, algebraic saddle duality `(1 + r(d, R)) / (1 - r(d, R)) = 1 / r(R, d)`,
     domination-ratio symmetry `Λ_res(d, R) = Λ_res(R, d)`, and boundary bounds
     `Λ_res(1, R) < e` and `Λ_res(d, 1) < e`.
   * `delannoy_volume_sandwich` (`Theorem 1.1(c)`): Continuous `ℓ₁^d` volume `(2R)^d / d!` and
     trapezoidal-secant / unit-cube sandwich `(2⌊R⌋₊)^d / d! ≤ D(d, ⌊R⌋₊) ≤ (2R + d)^d / d!`.

2. **Theorem 1.2 — Coordinatewise Fubini Lift, `ℓ^p(ℤ^d)` Cross-Polytope Bounds, & Weak-`(1,1)`
   Transference:**
   * `coordinate_fubini_lp_lift` (`Theorem 1.2(a)`, *Unconditional*): Fiberwise 1D-to-`ℤ^d` Fubini
     lift preserving `ℓ^p` operator norm `≤ p / (p - 1)` (`1 < p < ∞`) and `≤ 1` (`p = ∞`).
   * `resolvent_maximal_lp_norm_le_conjugate` (`Theorem 1.2(b)`): Exact `ℓ^∞(ℤ^d)` isometry,
     pointwise domination `G_*^{⊗d} f ≤ M_{*, B_1^d}^{ℤ^d} f` (*unconditional*), and dimension-free
     `ℓ^p(ℤ^d)` norm `≤ p / (p - 1)` (`1 < p < ∞`) under probability-mixture representation with
     symmetric Markov semigroup `p'` bound (Ciccone–Hormozi–Madrid–Niksiński–Wróbel 2026,
     `arXiv:2610.10247v1`, Theorem 2.1).
   * `cross_polytope_maximal_lp_bound` (`Theorem 1.2(c)`): Under the uniform Delannoy saddle bound
     `Λ_res(d, m) ≤ C_* √(min(d, m))` (Kosz–Niksiński–Wróbel 2026, `arXiv:2604.15844v1`,
     Theorem 1.4) and the probability-mixture `p'` bound, restricted-radius discrete cross-polytope
     maximal operators satisfy `‖M_{*, E, B_1^d}^{ℤ^d} f‖_{ℓ^p} ≤ C_* √(min(d, max(1, R_max))) p' ‖f‖_{ℓ^p}`
     across all `1 < p < ∞` (closing KNW's open `1 < p < 2, R < d^{3/2}` polynomial/dimension-free gap).
   * `cross_polytope_full_radius_weak_one_one` (`Theorem 1.2(d)`): Unconditional small-scale
     (`R ≤ d²`) `2^m`-bucket strong `(ℓ¹, ℓ¹)` bound `≤ 20 d log(1 + d) ‖f‖_{ℓ¹}`, plus full-radius
     `20 d log(1 + d) + e C_cont` weak-`(1, 1)` bound under continuous centered `ℓ₁^d`-ball
     constant `C_cont` (Stein–Strömberg 1983, Theorem 1).
   * `cross_polytope_dyadic_weak_one_one` (`Theorem 1.2(e)`): Dyadic `(2 log d / log 2 + 1) +
     ⌈log_2(d + 1)⌉ e C_lac` weak-`(1, 1)` bound (`d ≥ 2`) under continuous `d`-lacunary `ℓ₁^d`-ball
     constant `C_lac` (Aldaz 2017, Theorem 5.1).

3. **Theorem 1.3 — Discrete Lattice Bessel Heat, Obstacle Partial Balayage, & Discrete Euclidean
   Balls (`O(d log(1 + d))` Full vs. `O(√d log(1 + d))` Dyadic):**
   * `discrete_obstacle_balayage_and_boundary_flux` (`Theorem 1.3(a)`, *Unconditional*): Divisible
     sandpile KKT active-set mass bound `κ |Ω| ≤ ∑_{x ∈ Q} ν(x)`, Stirling Gamma-resolvent bound
     `r^j e^{-r} / j! ≤ (j + 1)^{-1/2}`, and zero-`2d`-loss `ℓ^∞` boundary-flux absorption bound
     `0 ≤ ρ_j(x) ≤ (j + 1)^{-1/2} κ`.
   * `discrete_bessel_heat_unit_ball_and_corner` (`Theorem 1.3(b)`, *Unconditional*): Continuous-time
     Bessel heat domination `(1 / |B_1^d|) / p_{1/(2d)}^{ℤ^d}(z) ≤ (2 e d) / (2d + 1) < e` on `B_1^d`,
     mesoscopic corner factorization `p_t^{ℤ^d}(1, …, 1) = (e^{-2t} I_1(2t))^d`, and telescopic
     Bessel-ratio product bound.
   * `discrete_euclid_ball_volume_and_bucket_l1` (`Theorem 1.3(c)`, *Unconditional*): Unit-cube
     volume sandwich around `B_k^d`, `22 d log(1 + d)` strong `(ℓ¹, ℓ¹)` bound up to `k ≤ d³`, and
     `5 log(1 + d)` strong `(ℓ¹, ℓ¹)` bound on small dyadic scales `(2^m)² ≤ d³`.
   * `discrete_euclid_ball_weak_one_one_bounds` (`Theorem 1.3(d)`): Jacobi-theta-free synthesis at
     cutoff `k = d³` giving `(5 + C_dom C_heat) √d log(1 + d)` dyadic and
     `(22 + C_dom C_heat) d log(1 + d)` full-radius discrete Euclidean-ball weak-`(1, 1)` bounds
     under the explicit discrete Bessel-heat logarithmic weak-`(1, 1)` hypothesis `C_heat` (the
     `ℤ^n` counterpart of Spector–Stockdale 2026, `arXiv:2609.05377v2`, Theorem 1.2) and the
     macroscopic `k > n³` Bessel heat lower bound `c_bessel`, with `C_dom = 3 e / c_bessel`.

4. **Theorem 1.4 — Combinatorial Active-Shell Freeze & Sub-Mesoscopic Bipartite Shell-Jump Bounds
   (*Unconditional*):**
   * `active_shell_freeze_and_continuum_jump` (`Theorem 1.4(a)`): Exact active-shell freeze
     `⌊k (1 + 1/(3d))²⌋₊ = k` and `B_2(0, (1 + 1/(3d))√k) ∩ ℤ^d = B_2(0, √k) ∩ ℤ^d` across `1 ≤ k ≤ d`
     (`d ≥ 1`, in particular `d ≥ 2`), contrasted against continuum radii `r = 1 - ε` where
     `|B_2(0, (1 + 1/(3d)) r) ∩ ℤ^d| / |B_2(0, r) ∩ ℤ^d| = 2d + 1`.
   * `delannoy_active_shell_microdoubling` (`Theorem 1.4(b)`): Active-shell `(2d)`-microdoubling
     on `(ℤ^d, ‖·‖₁)`: exact freeze for `1 ≤ m < 2d` and `< e^{3/4}` for `m ≥ 2d²`.
   * `bipartite_shell_jump_and_minkowski_sum` (`Theorem 1.4(c)`): Exact bipartite shell-jump
     `2 (d - m) |S_m^d| ≤ (m + 1) |S_{m+1}^d|` (`0 ≤ m ≤ d`), cumulative ball jump
     `2 (d - k) |B_k^d| < (k + 1) |B_{k+1}^d|` (`3k + 1 < 2d`, and `4 |B_k^d| < |B_{k+1}^d|` when
     `3(k + 1) ≤ d`), and Minkowski sum inclusion `B_{k+1}^d ⊆ B_k^d + B_1^d`.
-/

noncomputable section

open Set MeasureTheory Real
open scoped ENNReal BigOperators

namespace DiscreteLatticeStatements

/-! ## Part I — Tensor-Product Resolvents, Delannoy Duality, & Cross-Polytope Bounds -/

/-- **Theorem 1.1(a) (Discrete Resolvent PDE, `ℓ₁^d` Sphere Factorization, & Laplace Mixture):**
For every `r ∈ (0, 1)`, `d : ℕ`, `k : ℤ`, `x : Fin d → ℤ`, `τ > 0`, and `lam ≥ 0`, the normalized
1D kernel `G_r(n) = ((1 - r) / (1 + r)) r^{|n|}` solves `(I - (r / (1 - r)²) Δ_ℤ) G_r = δ_0`, its
`d`-fold tensor product factors solely through `‖x‖₁ = ∑_j |x_j|` and sums to `1` on `ℤ^d`, and
`(1 + τ lam)⁻¹ = ∫_{0}^∞ e^{-u} e^{-u τ lam} du`. -/
theorem resolvent_pde_factorization_and_normalization
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (d : ℕ) (k : ℤ) (x : Fin d → ℤ)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam) :
    let G1 : ℤ → ℝ := fun n => ((1 - r) / (1 + r)) * r ^ n.natAbs
    let Gd : (Fin d → ℤ) → ℝ := fun y => ∏ j : Fin d, G1 (y j)
    (G1 k - (r / (1 - r) ^ 2) * (G1 (k + 1) + G1 (k - 1) - 2 * G1 k) =
        if k = 0 then 1 else 0) ∧
      (Gd x = ((1 - r) / (1 + r)) ^ d * r ^ (∑ j : Fin d, (x j).natAbs)) ∧
      (∑' y : (Fin d → ℤ), Gd y) = 1 ∧
      ((1 + τ * lam)⁻¹ = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-u * τ * lam)) :=
  ⟨DiscreteLatticeBounds.gResolvent1D_discrete_pde hr k,
   DiscreteLatticeBounds.gResolventTensor_eq d r x,
   DiscreteLatticeBounds.tsum_gResolventTensor d hr,
   DiscreteLatticeBounds.laplace_mixture_symbol hτ hlam⟩

/-- **Theorem 1.1(b) (Delannoy Symmetry, `(d ↔ R)` Saddle Duality, & Boundary `< e` Bounds):**
For all integers `d ≥ 1` and `R ≥ 1`, the Delannoy cross-polytope cardinality `D(d, R)`, saddle
parameter `r(d, R) = (√(d² + R²) - d) / R`, and resolvent domination ratio `Λ_res(d, R)` satisfy
`D(d, R) = D(R, d)`, `(1 + r(d, R)) / (1 - r(d, R)) = 1 / r(R, d)`, `Λ_res(d, R) = Λ_res(R, d)`,
`Λ_res(1, R) < e`, and `Λ_res(d, 1) < e`. -/
theorem delannoy_symmetry_and_saddle_duality {d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    let B1 (n m : ℕ) : Finset (Fin n → ℤ) :=
      (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun x => ∑ j : Fin n, (x j).natAbs ≤ m)
    let D (n m : ℕ) : ℕ := (B1 n m).card
    let r (n m : ℕ) : ℝ := (Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - (n : ℝ)) / (m : ℝ)
    let Lambda_res (n m : ℕ) : ℝ :=
      (1 / (D n m : ℝ)) * ((1 + r n m) / (1 - r n m)) ^ n * (r n m) ^ (-(m : ℝ))
    D d R = D R d ∧
      (1 + r d R) / (1 - r d R) = 1 / r R d ∧
      Lambda_res d R = Lambda_res R d ∧
      Lambda_res 1 R < Real.exp 1 ∧
      Lambda_res d 1 < Real.exp 1 := by
  dsimp only
  have h1R : DiscreteLatticeBounds.Lambda_res 1 R < Real.exp 1 := by
    have h := DiscreteLatticeBounds.Lambda_res_one_left_lt_exp hR
    have hmin : min (1 : ℝ) (R : ℝ) = 1 := min_eq_left (by exact_mod_cast hR)
    simpa [hmin] using h
  have hd1 : DiscreteLatticeBounds.Lambda_res d 1 < Real.exp 1 := by
    have h := DiscreteLatticeBounds.Lambda_res_one_right_lt_exp hd
    have hmin : min (d : ℝ) (1 : ℝ) = 1 := min_eq_right (by exact_mod_cast hd)
    simpa [hmin] using h
  exact ⟨DiscreteLatticeBounds.delannoy_symm d R,
         DiscreteLatticeBounds.rSaddle_duality hd hR,
         DiscreteLatticeBounds.Lambda_res_symm hd hR,
         h1R,
         hd1⟩

/-- **Theorem 1.1(c) (Continuous `ℓ₁^d` Ball Volume & Delannoy Volume Sandwich):**
For every integer `d ≥ 1` and real `R ≥ 0`, `vol(B_1^d(0, R)) = (2R)^d / d!` and
`(2 ⌊R⌋₊)^d / d! ≤ D(d, ⌊R⌋₊) ≤ (2 ⌊R⌋₊ + d)^d / d! ≤ (2 R + d)^d / d!`. -/
theorem delannoy_volume_sandwich {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    let B1 (n m : ℕ) : Finset (Fin n → ℤ) :=
      (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun x => ∑ j : Fin n, (x j).natAbs ≤ m)
    let D (n m : ℕ) : ℕ := (B1 n m).card
    volume {u : Fin d → ℝ | (∑ j : Fin d, |u j|) ≤ R} =
        ENNReal.ofReal ((2 * R) ^ d / (d.factorial : ℝ)) ∧
      (2 * (⌊R⌋₊ : ℝ)) ^ d / (d.factorial : ℝ) ≤ (D d ⌊R⌋₊ : ℝ) ∧
      (D d ⌊R⌋₊ : ℝ) ≤ (2 * (⌊R⌋₊ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ∧
      (2 * (⌊R⌋₊ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ≤
        (2 * R + (d : ℝ)) ^ d / (d.factorial : ℝ) := by
  dsimp only
  have hvol : volume {u : Fin d → ℝ | (∑ j : Fin d, |u j|) ≤ R} =
      ENNReal.ofReal ((2 * R) ^ d / (d.factorial : ℝ)) := by
    simpa [DiscreteLatticeBounds.l1Ball] using DiscreteLatticeBounds.volume_l1Ball d 0 hR
  have hsand := DiscreteLatticeBounds.delannoy_volume_sandwich hd hR
  exact ⟨hvol, hsand.1, hsand.2.1, hsand.2.2⟩

/-- **Theorem 1.2(a) (Coordinatewise 1D-to-`ℤ^d` Fubini `ℓ^p` & `ℓ^∞` Lift):**
For every `d : ℕ`, coordinate `j : Fin d`, `1 < p < ∞`, and 1D operator `T1 : (ℤ → ℝ) → ℤ → ENNReal`
with `ℓ^p(ℤ)` norm `≤ p / (p - 1)` (respectively `ℓ^∞(ℤ)` norm `≤ 1`), its fiberwise lift along
coordinate `j` preserves the identical dimension-free constant on `ℤ^d`. -/
theorem coordinate_fubini_lp_lift (d : ℕ) (j : Fin d) (T1 : (ℤ → ℝ) → ℤ → ENNReal)
    {p : ℝ} (hp : 1 < p)
    (hT1_lp : ∀ g : ℤ → ℝ,
      (∑' k : ℤ, (T1 g k) ^ p) ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' k : ℤ, ‖g k‖ₑ ^ p)
    (hT1_inf : ∀ g : ℤ → ℝ, (⨆ k : ℤ, T1 g k) ≤ ⨆ k : ℤ, ‖g k‖ₑ)
    (f : (Fin d → ℤ) → ℝ) :
    let T_coord : (Fin d → ℤ) → ENNReal :=
      fun x => T1 (fun k : ℤ => f (Function.update x j k)) (x j)
    eLpNorm T_coord (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) Measure.count ∧
      (⨆ x : (Fin d → ℤ), T_coord x) ≤ ⨆ x : (Fin d → ℤ), ‖f x‖ₑ :=
  ⟨DiscreteLatticeBounds.liftCoord1D_eLpNorm_le d j T1 hp hT1_lp f,
   DiscreteLatticeBounds.liftCoord1D_iSup_le d j T1 hT1_inf f⟩

/-- **Theorem 1.2(b) (Dimension-Free `ℓ^p(ℤ^d)` Norm `≤ p / (p - 1)` & `ℓ^∞` Isometry of `G_*^{⊗d}`):**
For every `d : ℕ` and `f : ℤ^d → ℝ`, `G_*^{⊗d}` satisfies the unconditional `ℓ^∞(ℤ^d)` isometry
`⨆_x G_*^{⊗d} |f|(x) = ⨆_x ‖f(x)‖ₑ` (`.1`) and unconditional pointwise domination
`G_*^{⊗d} f(x) ≤ M_{*, B_1^d}^{ℤ^d} f(x)` (`.2.1`); furthermore (`.2.2`), for every `1 < p < ∞` and
probability-space Laplace mixture `(G_r^{⊗d} * f)(x) = ∫ u, T u (r/(1-r)²) f x ∂P` whose fibers
satisfy the symmetric Markov semigroup maximal bound `≤ (p / (p - 1))^p`, one has
`‖G_*^{⊗d} f‖_{ℓ^p(ℤ^d)} ≤ (p / (p - 1)) ‖f‖_{ℓ^p(ℤ^d)}`. -/
theorem resolvent_maximal_lp_norm_le_conjugate (d : ℕ) (f : (Fin d → ℤ) → ℝ) :
    let Gd (r : ℝ) (y : Fin d → ℤ) : ℝ :=
      ∏ j : Fin d, (((1 - r) / (1 + r)) * r ^ (y j).natAbs)
    let Gmax (x : Fin d → ℤ) : ENNReal :=
      ⨆ r : ℝ, ⨆ _ : r ∈ Ioo (0 : ℝ) 1, ‖∑' y : (Fin d → ℤ), Gd r y * f (x - y)‖ₑ
    let GmaxAbs (x : Fin d → ℤ) : ENNReal :=
      ⨆ r : ℝ, ⨆ _ : r ∈ Ioo (0 : ℝ) 1,
        ∑' y : (Fin d → ℤ), ENNReal.ofReal (Gd r y) * ‖f (x - y)‖ₑ
    let B1 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun y => ∑ j : Fin d, (y j).natAbs ≤ m)
    let M_cross (x : Fin d → ℤ) : ENNReal :=
      ⨆ m : ℕ, ENNReal.ofReal ((1 / ((B1 m).card : ℝ)) * ∑ y ∈ B1 m, |f (x - y)|)
    (⨆ x : (Fin d → ℤ), GmaxAbs x) = (⨆ x : (Fin d → ℤ), ‖f x‖ₑ) ∧
      (∀ x : (Fin d → ℤ), Gmax x ≤ M_cross x) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ) {p : ℝ}, 1 < p →
        (∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : Fin d → ℤ,
          (∑' y : (Fin d → ℤ), Gd r y * f (x - y)) =
            ∫ u, T u (r / (1 - r) ^ 2) f x ∂P) →
        (∀ x : Fin d → ℤ,
          AEMeasurable (fun u => ⨆ τ : ℝ, ⨆ _ : 0 < τ, ‖T u τ f x‖ₑ) P) →
        (∀ᵐ u ∂P,
          (∑' x : (Fin d → ℤ), (⨆ τ : ℝ, ⨆ _ : 0 < τ, ‖T u τ f x‖ₑ) ^ p) ≤
            ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) →
        eLpNorm Gmax (ENNReal.ofReal p) Measure.count ≤
          ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) Measure.count) := by
  dsimp only
  refine ⟨DiscreteLatticeBounds.gResolventMaximalAbs_iSup_eq d f, fun x => ?_, ?_⟩
  · exact le_trans (DiscreteLatticeBounds.gResolventMaximal_le_abs d f x)
      (DiscreteLatticeBounds.gResolventMaximalAbs_le_crossPolytopeMaximal d f x)
  · intro Ω _ P _ T p hp hmix hmeas hsemigroup
    exact DiscreteLatticeBounds.gResolventMaximal_eLpNorm_le_of_mixture P T hp f hmix hmeas hsemigroup

/-- **Theorem 1.2(c) (Cross-Polytope `ℓ^p(ℤ^d)` Bound Across All `1 < p < ∞` & All Radius Sets):**
Assuming `0 < C_*` bounds the Delannoy saddle ratio `Λ_res(n, m) ≤ C_* √(min(n, m))` for all
`n, m ≥ 1` and `(G_r^{⊗d} * |f|)(x) = ∫ u, T u (r/(1-r)²) |f| x ∂P` with fiberwise `p'` bound,
for every `d ≥ 1`, `1 < p < ∞`, and radius set `E` bounded above by `R_max`,
`‖M_{*, E, B_1^d}^{ℤ^d} f‖_{ℓ^p(ℤ^d)} ≤ C_* √(min(d, max(1, R_max))) (p / (p - 1)) ‖f‖_{ℓ^p(ℤ^d)}`. -/
theorem cross_polytope_maximal_lp_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {C_star : ℝ} (hC_pos : 0 < C_star)
    (hSaddle :
      let B1 (n m : ℕ) : Finset (Fin n → ℤ) :=
        (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
          (fun y => ∑ j : Fin n, (y j).natAbs ≤ m)
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        let r := (Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) - (n : ℝ)) / (m : ℝ)
        (1 / ((B1 n m).card : ℝ)) * ((1 + r) / (1 - r)) ^ n * r ^ (-(m : ℝ)) ≤
          C_star * Real.sqrt (min (n : ℝ) (m : ℝ)))
    {d : ℕ} (hd : 1 ≤ d) {E : Set ℝ} {R_max : ℝ} (hE : ∀ R ∈ E, R ≤ R_max)
    (T : Ω → ℝ → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ) {p : ℝ} (hp : 1 < p)
    (f : (Fin d → ℤ) → ℝ)
    (hmix : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : Fin d → ℤ,
      (∑' y : (Fin d → ℤ),
          (∏ j : Fin d, (((1 - r) / (1 + r)) * r ^ (y j).natAbs)) * |f (x - y)|) =
        ∫ u, T u (r / (1 - r) ^ 2) (fun y => |f y|) x ∂P)
    (hmeas : ∀ x : Fin d → ℤ,
      AEMeasurable (fun u => ⨆ τ : ℝ, ⨆ _ : 0 < τ, ‖T u τ (fun y => |f y|) x‖ₑ) P)
    (hsemigroup : ∀ᵐ u ∂P,
      (∑' x : (Fin d → ℤ), (⨆ τ : ℝ, ⨆ _ : 0 < τ, ‖T u τ (fun y => |f y|) x‖ₑ) ^ p) ≤
        ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ^ p) :
    let B1 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun y => ∑ j : Fin d, (y j).natAbs ≤ m)
    let M_E (x : Fin d → ℤ) : ENNReal :=
      ⨆ R : ℝ, ⨆ _ : R ∈ E, ⨆ _ : 0 ≤ R,
        ENNReal.ofReal ((1 / ((B1 ⌊R⌋₊).card : ℝ)) * ∑ y ∈ B1 ⌊R⌋₊, |f (x - y)|)
    eLpNorm M_E (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (C_star * Real.sqrt (min (d : ℝ) (max 1 R_max)) * (p / (p - 1))) *
        eLpNorm f (ENNReal.ofReal p) Measure.count :=
  DiscreteLatticeBounds.crossPolytopeMaximalOn_eLpNorm_le P ⟨hC_pos, hSaddle⟩ hd hE T hp f
    hmix hmeas hsemigroup

/-- **Theorem 1.2(d) (Small-Scale Strong `(ℓ¹, ℓ¹)` & Full-Radius `O(d log(1 + d))` Cross-Polytope
Weak-`(1, 1)` Bound):**
For every `d ≥ 1` and `f : ℤ^d → ℝ`, small cross-polytope radii `R ≤ d²` satisfy the unconditional
strong `(ℓ¹, ℓ¹)` bound `≤ 20 d log(1 + d) ‖f‖_{ℓ¹(ℤ^d)}` (`.1`), and (`.2`) given any continuous
centered `ℓ₁^d`-ball weak-`(1, 1)` constant `C_cont ≥ 0` on `ℝ^d`, the full-radius discrete
cross-polytope maximal operator satisfies weak-`(1, 1)` bound `20 d log(1 + d) + e C_cont`. -/
theorem cross_polytope_full_radius_weak_one_one {d : ℕ} (hd : 1 ≤ d)
    (f : (Fin d → ℤ) → ℝ) :
    let B1 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun y => ∑ j : Fin d, (y j).natAbs ≤ m)
    let Avg (m : ℕ) (x : Fin d → ℤ) : ℝ :=
      (1 / ((B1 m).card : ℝ)) * ∑ y ∈ B1 m, |f (x - y)|
    (∑' x : (Fin d → ℤ), ⨆ R : ℕ, ⨆ _ : R ≤ d ^ 2, ENNReal.ofReal (Avg R x)) ≤
        ENNReal.ofReal (20 * (d : ℝ) * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ∧
      (∀ {C_cont : ℝ}, 0 ≤ C_cont →
        (∀ g : (Fin d → ℝ) → ℝ, Measurable g → ∀ a : ℝ, 0 < a →
          ENNReal.ofReal a * volume {u : Fin d → ℝ |
              ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : 0 < r,
                (volume {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r})⁻¹ *
                  ∫⁻ w in {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r}, ‖g w‖ₑ} ≤
            ENNReal.ofReal C_cont * ∫⁻ w, ‖g w‖ₑ) →
        ∀ lam : ℝ, 0 < lam →
          ENNReal.ofReal lam *
              Measure.count {x : Fin d → ℤ | ENNReal.ofReal lam < ⨆ R : ℕ, ENNReal.ofReal (Avg R x)} ≤
            ENNReal.ofReal (20 * (d : ℝ) * Real.log (1 + (d : ℝ)) + Real.exp 1 * C_cont) *
              ∑' x : (Fin d → ℤ), ‖f x‖ₑ) := by
  dsimp only
  have hbc := DiscreteLatticeBounds.bucketCount_le_ten_mul_dim_log hd
  have h2bc : (2 : ENNReal) * (DiscreteLatticeBounds.bucketCount d : ENNReal) ≤
      ENNReal.ofReal (20 * (d : ℝ) * Real.log (1 + (d : ℝ))) := by
    have hrew : (2 : ENNReal) * (DiscreteLatticeBounds.bucketCount d : ENNReal) =
        ENNReal.ofReal (2 * (DiscreteLatticeBounds.bucketCount d : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hrew]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨?_, fun {C_cont} hC_nn hCont lam hlam => ?_⟩
  · exact (DiscreteLatticeBounds.tsum_small_radii_le_bucketCount d f).trans
      (mul_le_mul' h2bc le_rfl)
  · have hCont' : DiscreteLatticeBounds.ContinuousL1BallWeakBound d C_cont := by
      refine ⟨hC_nn, fun g hg a ha => ?_⟩
      unfold DiscreteLatticeBounds.contL1Maximal DiscreteLatticeBounds.contL1MaximalOn
      have hsup : ∀ u : Fin d → ℝ,
          (⨆ r : ℝ, ⨆ _ : r ∈ Ioi (0 : ℝ), ⨆ _ : 0 < r,
            (volume (DiscreteLatticeBounds.l1Ball d u r))⁻¹ *
              ∫⁻ w in DiscreteLatticeBounds.l1Ball d u r, ‖g w‖ₑ) =
          (⨆ r : ℝ, ⨆ _ : 0 < r,
            (volume {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r})⁻¹ *
              ∫⁻ w in {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r}, ‖g w‖ₑ) := by
        intro u
        congr 1; ext r
        by_cases hr : 0 < r <;> simp [Set.mem_Ioi, hr, DiscreteLatticeBounds.l1Ball]
      simp_rw [hsup]
      exact hCont g hg a ha
    have hw := DiscreteLatticeBounds.crossPolytopeMaximal_weakOneOne hd hCont' f lam hlam
    have hcoef :
        ENNReal.ofReal (2 * (DiscreteLatticeBounds.bucketCount d : ℝ) + Real.exp 1 * C_cont) ≤
          ENNReal.ofReal (20 * (d : ℝ) * Real.log (1 + (d : ℝ)) + Real.exp 1 * C_cont) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact hw.trans (mul_le_mul' hcoef le_rfl)

/-- **Theorem 1.2(e) (Dyadic Discrete Cross-Polytope `O(log(1 + d))` Weak-`(1, 1)` Bound):**
For every `d ≥ 2`, given a continuous `d`-lacunary `ℓ₁^d`-ball weak-`(1, 1)` constant `C_lac ≥ 0`
on `ℝ^d`, the dyadic discrete cross-polytope maximal operator satisfies weak-`(1, 1)` bound
`(2 log d / log 2 + 1) + ⌈log_2(d + 1)⌉ e C_lac`. -/
theorem cross_polytope_dyadic_weak_one_one {d : ℕ} (hd : 2 ≤ d)
    {C_lac : ℝ} (hC_nn : 0 ≤ C_lac)
    (hLac : ∀ (S : Set ℝ), (∀ r ∈ S, 0 < r) →
      (∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ < r₂ → (d : ℝ) * r₁ ≤ r₂) →
      ∀ g : (Fin d → ℝ) → ℝ, Measurable g → ∀ a : ℝ, 0 < a →
        ENNReal.ofReal a * volume {u : Fin d → ℝ |
            ENNReal.ofReal a < ⨆ r : ℝ, ⨆ _ : r ∈ S, ⨆ _ : 0 < r,
              (volume {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r})⁻¹ *
                ∫⁻ w in {w : Fin d → ℝ | (∑ j : Fin d, |w j - u j|) ≤ r}, ‖g w‖ₑ} ≤
          ENNReal.ofReal C_lac * ∫⁻ w, ‖g w‖ₑ)
    (f : (Fin d → ℤ) → ℝ) :
    let B1 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun y => ∑ j : Fin d, (y j).natAbs ≤ m)
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam *
          Measure.count {x : Fin d → ℤ |
            ENNReal.ofReal lam <
              ⨆ m : ℕ, ENNReal.ofReal ((1 / ((B1 (2 ^ m)).card : ℝ)) *
                ∑ y ∈ B1 (2 ^ m), |f (x - y)|)} ≤
        ENNReal.ofReal (2 * Real.log (d : ℝ) / Real.log 2 + 1 +
            (Nat.clog 2 (d + 1) : ℝ) * Real.exp 1 * C_lac) *
          ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  dsimp only
  have hLac' : DiscreteLatticeBounds.ContinuousLacunaryL1WeakBound d C_lac :=
    ⟨hC_nn, fun S hSpos hSlac g hg a ha => by
      simpa [DiscreteLatticeBounds.contL1MaximalOn, DiscreteLatticeBounds.l1Ball] using
        hLac S hSpos hSlac g hg a ha⟩
  exact DiscreteLatticeBounds.dyadic_crossPolytopeMaximal_weakOneOne hd hLac' f

/-! ## Part II — Discrete Bessel Heat, Obstacle Balayage, & Discrete Euclidean Balls -/

/-- **Theorem 1.3(a) (Discrete Obstacle Partial Balayage Mass & Zero-`2d`-Loss Boundary Flux):**
On `ℤ^d`, divisible-sandpile partial balayage on `Ω ⊆ Q` satisfies `κ |Ω| ≤ ∑_{x ∈ Q} ν(x)`, the
scalar Gamma-resolvent kernel satisfies `r^j e^{-r} / j! ≤ (j + 1)^{-1/2}` (`r ≥ 0`), and the
boundary-flux absorption layer `ρ_j` satisfies `0 ≤ ρ_j(x) ≤ (j + 1)^{-1/2} κ` at every `x ∈ ℤ^d`
with zero `2d` trace loss. -/
theorem discrete_obstacle_balayage_and_boundary_flux {d : ℕ}
    (Q Ω : Finset (Fin d → ℤ)) (hΩQ : Ω ⊆ Q)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (j : ℕ)
    (u ν z_j : (Fin d → ℤ) → ℝ)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_pos : ∀ y ∈ Ω, 0 < u y)
    (hu_extQ : ∀ x ∉ Q, u x = 0) (hu_extΩ : ∀ x ∉ Ω, u x = 0)
    (hμ_nn : ∀ x ∈ Q,
      0 ≤ ν x + ∑ i : Fin d,
        (u (Function.update x i (x i + 1)) + u (Function.update x i (x i - 1)) - 2 * u x))
    (hμ_act : ∀ x ∈ Ω,
      ν x + (∑ i : Fin d,
        (u (Function.update x i (x i + 1)) + u (Function.update x i (x i - 1)) - 2 * u x)) = κ)
    (hlap_ext : ∀ x ∉ Ω,
      (∑ i : Fin d,
        (u (Function.update x i (x i + 1)) + u (Function.update x i (x i - 1)) - 2 * u x)) ≤ κ)
    (hz_nn : ∀ y ∈ Ω, 0 ≤ z_j y)
    (hz_dom : ∀ y ∈ Ω, z_j y ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * u y)
    (x : Fin d → ℤ) :
    let nbrs (w : Fin d → ℤ) : Finset (Fin d → ℤ) :=
      Finset.univ.image (fun i : Fin d => Function.update w i (w i + 1)) ∪
        Finset.univ.image (fun i : Fin d => Function.update w i (w i - 1))
    let rho_j : ℝ := if x ∈ Ω then (κ / u x) * z_j x else ∑ y ∈ nbrs x ∩ Ω, z_j y
    κ * (Ω.card : ℝ) ≤ (∑ w ∈ Q, ν w) ∧
      r ^ j * Real.exp (-r) / (j.factorial : ℝ) ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ∧
      0 ≤ rho_j ∧
      rho_j ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * κ := by
  dsimp only
  have hm := DiscreteLatticeBounds.discrete_obstacle_active_card_le Q Ω hΩQ u ν hu_nn hu_extQ
    hμ_nn hμ_act
  have hst := DiscreteLatticeBounds.pow_mul_exp_neg_div_factorial_le j hr
  have hflux := DiscreteLatticeBounds.boundaryFluxLayer_linfty_le Ω hκ j u z_j hu_pos hu_extΩ
    hlap_ext hz_nn hz_dom x
  exact ⟨hm, hst, hflux.1, hflux.2⟩

/-- **Theorem 1.3(b) (Bessel Heat `k = 1` Domination `< e`, Hypercube Corner Factorization, &
Telescopic Bessel-Ratio Bound):**
For every `d ≥ 1`, `z ∈ B_1^d` (`|B_1^d| = 2d + 1`), `t : ℝ`, `τ > 0`, and `m : ℕ`, the
continuous-time Bessel heat kernel `p_s^{ℤ^d}(w) = ∏_{j=1}^d e^{-2s} I_{|w_j|}(2s)` satisfies
`(1 / |B_1^d|) / p_{1/(2d)}^{ℤ^d}(z) ≤ (2 e d) / (2d + 1) < e`, exact corner factorization
`p_t^{ℤ^d}(1, …, 1) = (e^{-2t} I_1(2t))^d` at `(1, …, 1) ∈ B_d^d`, and the telescopic Bessel-ratio
product bound `≤ exp(m² / (2τ) + m² / τ²)`. -/
theorem discrete_bessel_heat_unit_ball_and_corner {d : ℕ} (hd : 1 ≤ d)
    {z : Fin d → ℤ}
    (hz : z ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))).filter
      (fun w => ∑ j : Fin d, (w j).natAbs ^ 2 ≤ 1))
    (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    let B2 (k : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
        (fun w => ∑ j : Fin d, (w j).natAbs ^ 2 ≤ k)
    let besselI (k : ℕ) (s : ℝ) : ℝ :=
      ∑' n : ℕ, (s / 2) ^ (k + 2 * n) / ((n.factorial : ℝ) * ((k + n).factorial : ℝ))
    let pHeat (s : ℝ) (w : Fin d → ℤ) : ℝ :=
      ∏ j : Fin d, (Real.exp (-2 * s) * besselI (w j).natAbs (2 * s))
    ((B2 1).card = 2 * d + 1) ∧
      ((1 / ((B2 1).card : ℝ)) / pHeat (1 / (2 * (d : ℝ))) z ≤
          (2 * Real.exp 1 * (d : ℝ)) / (2 * (d : ℝ) + 1) ∧
        (2 * Real.exp 1 * (d : ℝ)) / (2 * (d : ℝ) + 1) < Real.exp 1) ∧
      ((fun _ : Fin d => (1 : ℤ)) ∈ B2 d ∧
        pHeat t (fun _ : Fin d => (1 : ℤ)) = (Real.exp (-2 * t) * besselI 1 (2 * t)) ^ d) ∧
      (∏ j ∈ Finset.range m,
          (1 + ((j : ℝ) + 1 / 2) / τ + (((j : ℝ) + 1 / 2) / τ) ^ 2 / 2 +
            ((j : ℝ) + 1) / τ ^ 2)) ≤
        Real.exp ((m : ℝ) ^ 2 / (2 * τ) + (m : ℝ) ^ 2 / τ ^ 2) := by
  dsimp only
  have hdom := DiscreteLatticeBounds.discreteEuclidBall_one_heat_domination hd hz
  have hcor := DiscreteLatticeBounds.hypercube_corner_mem_and_heat_factorization d t
  exact ⟨DiscreteLatticeBounds.card_discreteEuclidBall_one d,
         ⟨hdom.2.1, hdom.2.2⟩,
         hcor,
         DiscreteLatticeBounds.macroscopic_bessel_ratio_prod_le_exp hτ m⟩

/-- **Theorem 1.3(c) (Discrete Euclidean-Ball Volume Sandwich & Unconditional `2^m`-Bucket Strong
`(ℓ¹, ℓ¹)` Bounds):**
For every `d ≥ 1`, `k ≥ d³`, and `f : ℤ^d → ℝ`, `|B_k^d| ≤ ω_d (√k + √d / 2)^d`,
`e⁻¹ ω_d k^{d/2} ≤ |B_k^d|`, `∑_x sup_{m ≤ d³} M_{√m} f(x) ≤ 22 d log(1 + d) ‖f‖_{ℓ¹}`, and
`∑_x sup_{(2^m)² ≤ d³} M_{2^m} f(x) ≤ 5 log(1 + d) ‖f‖_{ℓ¹}`. -/
theorem discrete_euclid_ball_volume_and_bucket_l1 {d : ℕ} (hd : 1 ≤ d)
    {k : ℕ} (hk : d ^ 3 ≤ k) (f : (Fin d → ℤ) → ℝ) :
    let omega_d : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
    let B2 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 ≤ m)
    let Avg (m : ℕ) (x : Fin d → ℤ) : ℝ :=
      (1 / ((B2 m).card : ℝ)) * ∑ z ∈ B2 m, |f (x - z)|
    ((B2 k).card : ℝ) ≤ omega_d * (Real.sqrt (k : ℝ) + Real.sqrt (d : ℝ) / 2) ^ d ∧
      Real.exp (-1) * omega_d * (k : ℝ) ^ ((d : ℝ) / 2) ≤ ((B2 k).card : ℝ) ∧
      (∑' x : (Fin d → ℤ), ⨆ m : ℕ, ⨆ _ : m ≤ d ^ 3, ENNReal.ofReal (Avg m x)) ≤
        ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ ∧
      (∑' x : (Fin d → ℤ),
          ⨆ m : ℕ, ⨆ _ : (2 ^ m) ^ 2 ≤ d ^ 3, ENNReal.ofReal (Avg ((2 ^ m) ^ 2) x)) ≤
        ENNReal.ofReal (5 * Real.log (1 + (d : ℝ))) * ∑' x : (Fin d → ℤ), ‖f x‖ₑ := by
  dsimp only
  have h1 := DiscreteLatticeBounds.card_discreteEuclidBall_le_omega_n hd k
  have h2 := (DiscreteLatticeBounds.macroscopic_card_discreteEuclidBall_ge hd hk).1
  have h3_raw := (DiscreteLatticeBounds.tsum_iSup_discreteEuclidBallAvg_le d (d ^ 3) f).2
  have hbc := DiscreteLatticeBounds.maxBucketIndex_cube_add_one_le hd
  have hcast :
      (2 : ENNReal) * ((DiscreteLatticeBounds.maxBucketIndex d (d ^ 3) + 1 : ℕ) : ENNReal) ≤
        ENNReal.ofReal (22 * (d : ℝ) * Real.log (1 + (d : ℝ))) := by
    have hrew :
        (2 : ENNReal) * ((DiscreteLatticeBounds.maxBucketIndex d (d ^ 3) + 1 : ℕ) : ENNReal) =
          ENNReal.ofReal (2 * ((DiscreteLatticeBounds.maxBucketIndex d (d ^ 3) + 1 : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hrew]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 := h3_raw.trans (mul_le_mul' hcast le_rfl)
  have h4 := DiscreteLatticeBounds.tsum_small_dyadic_discreteEuclidBallAvg_le hd f
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 1.3(d) (Full-Radius `O(d log(1 + d))` & Dyadic `O(√d log(1 + d))` Discrete Euclidean
Ball Weak-`(1, 1)` Bounds):**
Given a `C_heat log(1 + d)` weak-`(1, 1)` bound for the continuous-time Bessel discrete heat
maximal operator `ℋ_*^{ℤ^n}` and macroscopic (`k > n³`) Bessel heat lower bound
`c_bessel (n / (2 π e k))^{n/2} ≤ p_{k/(2n)}^{ℤ^n}(z)`, every `d ≥ 1` and `f : ℤ^d → ℝ` satisfy
the dyadic weak-`(1, 1)` bound `(5 + (3 e / c_bessel) C_heat) √d log(1 + d)` and the full-radius
weak-`(1, 1)` bound `(22 + (3 e / c_bessel) C_heat) d log(1 + d)`. -/
theorem discrete_euclid_ball_weak_one_one_bounds {C_heat c_bessel : ℝ}
    (hCheat : 0 < C_heat) (hcb : 0 < c_bessel)
    (hHeat :
      let besselI (m : ℕ) (s : ℝ) : ℝ :=
        ∑' q : ℕ, (s / 2) ^ (m + 2 * q) / ((q.factorial : ℝ) * ((m + q).factorial : ℝ))
      let pHeat (n : ℕ) (t : ℝ) (z : Fin n → ℤ) : ℝ :=
        ∏ j : Fin n, (Real.exp (-2 * t) * besselI (z j).natAbs (2 * t))
      ∀ (n : ℕ), 1 ≤ n → ∀ (g : (Fin n → ℤ) → ℝ), Summable (fun x => ‖g x‖) →
        ∀ lam : ℝ, 0 < lam →
          ENNReal.ofReal lam *
              Measure.count {x : Fin n → ℤ |
                ENNReal.ofReal lam <
                  ⨆ t : ℝ, ⨆ _ : 0 < t, ‖∑' y : (Fin n → ℤ), pHeat n t (x - y) * g y‖ₑ} ≤
            ENNReal.ofReal (C_heat * Real.log (1 + (n : ℝ))) * ∑' x : (Fin n → ℤ), ‖g x‖ₑ)
    (hBessel :
      let besselI (m : ℕ) (s : ℝ) : ℝ :=
        ∑' q : ℕ, (s / 2) ^ (m + 2 * q) / ((q.factorial : ℝ) * ((m + q).factorial : ℝ))
      let pHeat (n : ℕ) (t : ℝ) (z : Fin n → ℤ) : ℝ :=
        ∏ j : Fin n, (Real.exp (-2 * t) * besselI (z j).natAbs (2 * t))
      ∀ (n k : ℕ), 1 ≤ n → n ^ 3 < k →
        ∀ z ∈ (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
            (fun w => ∑ j : Fin n, (w j).natAbs ^ 2 ≤ k),
          c_bessel * ((n : ℝ) / (2 * Real.pi * Real.exp 1 * (k : ℝ))) ^ ((n : ℝ) / 2) ≤
            pHeat n ((k : ℝ) / (2 * (n : ℝ))) z)
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ) :
    let B2 (k : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
        (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 ≤ k)
    let Avg (k : ℕ) (x : Fin d → ℤ) : ℝ :=
      (1 / ((B2 k).card : ℝ)) * ∑ z ∈ B2 k, |f (x - z)|
    let C_dom : ℝ := 3 * Real.exp 1 / c_bessel
    (∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam *
          Measure.count {x : Fin d → ℤ |
            ENNReal.ofReal lam < ⨆ m : ℕ, ENNReal.ofReal (Avg ((2 ^ m) ^ 2) x)} ≤
        ENNReal.ofReal ((5 + C_dom * C_heat) * Real.sqrt (d : ℝ) * Real.log (1 + (d : ℝ))) *
          ∑' x : (Fin d → ℤ), ‖f x‖ₑ) ∧
    (∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam *
          Measure.count {x : Fin d → ℤ |
            ENNReal.ofReal lam < ⨆ k : ℕ, ENNReal.ofReal (Avg k x)} ≤
        ENNReal.ofReal ((22 + C_dom * C_heat) * (d : ℝ) * Real.log (1 + (d : ℝ))) *
          ∑' x : (Fin d → ℤ), ‖f x‖ₑ) := by
  dsimp only
  have hHeat' : DiscreteLatticeBounds.DiscreteHeatMaximalLogBound C_heat := ⟨hCheat, hHeat⟩
  have hDom' : DiscreteLatticeBounds.MacroscopicDiscreteBallHeatDomination
      (3 * Real.exp 1 / c_bessel) :=
    DiscreteLatticeBounds.macroscopicBesselHeatLowerBound_implies_domination ⟨hcb, hBessel⟩
  exact ⟨DiscreteLatticeBounds.dyadic_discreteEuclidBall_weakOneOne hHeat' hDom' hd f,
         DiscreteLatticeBounds.full_discreteEuclidBall_weakOneOne hHeat' hDom' hd f⟩

/-! ## Part III — Combinatorial Active-Shell Freeze & Bipartite Shell-Jump Lower Bounds -/

/-- **Theorem 1.4(a) (Exact Active-Shell Freeze on `(ℤ^d, ‖·‖₂)` vs. Continuum Radius Jump):**
For every `d ≥ 1` (in particular `d ≥ 2`) and `1 ≤ k ≤ d`, `⌊k (1 + 1/(3d))²⌋₊ = k`, so
`B_2(0, (1 + 1/(3d))√k) ∩ ℤ^d = B_2(0, √k) ∩ ℤ^d` and the active-shell `(3d)`-microdoubling
constant equals `1` identically; by contrast, for every `0 < ε ≤ 1 / (3d + 1)` (`r = 1 - ε < 1`),
`|B_2(0, r) ∩ ℤ^d| = 1` whereas `|B_2(0, (1 + 1/(3d)) r) ∩ ℤ^d| = 2d + 1`. -/
theorem active_shell_freeze_and_continuum_jump {d k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (3 * (d : ℝ) + 1)) :
    let B2 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 ≤ m)
    let r : ℝ := 1 - ε
    ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊ = k ∧
      B2 ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊ = B2 k ∧
      ({z : Fin d → ℤ |
          (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤
            ((1 + 1 / (3 * (d : ℝ))) * Real.sqrt (k : ℝ)) ^ 2} =
        {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ (Real.sqrt (k : ℝ)) ^ 2}) ∧
      ((B2 ⌊(k : ℝ) * (1 + 1 / (3 * (d : ℝ))) ^ 2⌋₊).card : ℝ) / ((B2 k).card : ℝ) = 1 ∧
      (B2 ⌊r ^ 2⌋₊).card = 1 ∧
      (B2 ⌊((1 + 1 / (3 * (d : ℝ))) * r) ^ 2⌋₊).card = 2 * d + 1 ∧
      {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ r ^ 2} = ({0} : Set (Fin d → ℤ)) ∧
      {z : Fin d → ℤ | (∑ j : Fin d, ((z j : ℝ)) ^ 2) ≤ ((1 + 1 / (3 * (d : ℝ))) * r) ^ 2} =
        (B2 1 : Set (Fin d → ℤ)) := by
  dsimp only
  have hfr := DiscreteLatticeBounds.discreteEuclidBall_active_shell_freeze hd hk1 hkd
  have hjp := DiscreteLatticeBounds.continuum_radius_below_one_microdoubling_jump hd hε_pos hε_le
  exact ⟨DiscreteLatticeBounds.floor_active_shell_thickening_eq hd hk1 hkd,
         hfr.1, hfr.2.1, hfr.2.2,
         hjp.2.2.1, hjp.2.2.2.1, hjp.2.2.2.2.1, hjp.2.2.2.2.2⟩

/-- **Theorem 1.4(b) (Active-Shell `(2d)`-Microdoubling on Delannoy Cross-Polytopes `(ℤ^d, ‖·‖₁)`):**
For every `d ≥ 1`, `D(d, ⌊m(1 + 1/(2d))⌋₊) = D(d, m)` for `1 ≤ m < 2d` and
`D(d, ⌊m(1 + 1/(2d))⌋₊) < e^{3/4} D(d, m)` for all `m ≥ 2d²`. -/
theorem delannoy_active_shell_microdoubling {d : ℕ} (hd : 1 ≤ d) :
    let B1 (m : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun x => ∑ j : Fin d, (x j).natAbs ≤ m)
    let D (m : ℕ) : ℕ := (B1 m).card
    (∀ m : ℕ, 1 ≤ m → m < 2 * d →
      ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ = m ∧
        D ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ = D m) ∧
    (∀ m : ℕ, 2 * d ^ 2 ≤ m →
      (D ⌊(m : ℝ) * (1 + 1 / (2 * (d : ℝ)))⌋₊ : ℝ) < Real.exp (3 / 4 : ℝ) * (D m : ℝ)) :=
  DiscreteLatticeBounds.delannoy_active_shell_freeze_and_macroscopic_bound hd

/-- **Theorem 1.4(c) (Sub-Mesoscopic Bipartite Shell-Jump Lower Bound, Cumulative Ball Jump, &
`B_1^d` Minkowski Sum Inclusion):**
For all `d, m : ℕ` (`m ≤ d`), double-counting zero-to-`±1` coordinate flips between `S_m^d` and
`S_{m+1}^d` yields `2 (d - m) |S_m^d| ≤ (m + 1) |S_{m+1}^d|`; whenever `3k + 1 < 2d`,
`2 (d - k) |B_k^d| < (k + 1) |B_{k+1}^d|` (in particular `4 |B_k^d| < |B_{k+1}^d|` for
`3(k + 1) ≤ d`); and `B_{k+1}^d ⊆ B_k^d + B_1^d` for all `d, k : ℕ`. -/
theorem bipartite_shell_jump_and_minkowski_sum (d m k : ℕ) (hm : m ≤ d) :
    let S (q : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(q : ℤ)) (q : ℤ))).filter
        (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 = q)
    let B2 (q : ℕ) : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(q : ℤ)) (q : ℤ))).filter
        (fun z => ∑ j : Fin d, (z j).natAbs ^ 2 ≤ q)
    2 * (d - m) * (S m).card ≤ (m + 1) * (S (m + 1)).card ∧
      2 * ((d : ℝ) - (m : ℝ)) * ((S m).card : ℝ) ≤ ((m : ℝ) + 1) * ((S (m + 1)).card : ℝ) ∧
      (3 * k + 1 < 2 * d →
        2 * ((d : ℝ) - (k : ℝ)) * ((B2 k).card : ℝ) < ((k : ℝ) + 1) * ((B2 (k + 1)).card : ℝ) ∧
          (3 * (k + 1) ≤ d → 4 * (B2 k).card < (B2 (k + 1)).card)) ∧
      (∀ w ∈ B2 (k + 1), ∃ z ∈ B2 k, ∃ e ∈ B2 1, w = z + e) :=
  ⟨DiscreteLatticeBounds.bipartite_shell_jump_nat d m,
   DiscreteLatticeBounds.bipartite_shell_jump_real hm,
   fun hk => DiscreteLatticeBounds.cumulative_discreteEuclidBall_jump_gt hk,
   DiscreteLatticeBounds.discreteEuclidBall_succ_subset_minkowski_sum d k⟩

end DiscreteLatticeStatements

end
