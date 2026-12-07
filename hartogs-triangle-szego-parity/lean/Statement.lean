import HartogsSzegoParity.MarcinkiewiczAndOrlicz
import HartogsSzegoParity.Hartogs2D
import HartogsSzegoParity.IteratedHartogs
import HartogsSzegoParity.FatHartogs

/-!
# Headline Statements: Endpoint Blow-Up Rates, Critical Zygmund–Orlicz Spaces, and Parity Alternation for Szegő Projections on Hartogs Triangles

Every theorem in this file is stated exclusively in terms of definitions from Mathlib4 and the
Lean 4 core libraries (verified mechanically in `Audit.lean` via `#statement_constants`).
No project-defined wrapper appears in any theorem signature below.

## Scope & Hypothesis Transparency

* **Unconditional concrete theorems:**
  - `hartogs2d_surface_mass_moments_and_orthogonality` (`Theorem 1.1(a)`),
  - `hartogs2d_rank_one_blowup_and_asymptotic_constants` (`Theorem 1.1(b)`),
  - `hartogs2d_lorentz_identity_and_critical_orlicz_counterexample` (`Theorem 1.1(c)`),
  - `iterated_hartogs_exponents_and_naive_refutation` (`Theorem 1.2(a)`),
  - `iterated_hartogs_measures_moments_and_laurent_lattice` (`Theorem 1.2(b)`),
  - `iterated_hartogs_unconditional_blowup_and_critical_orlicz` (`Theorem 1.2(c)`),
  - `fat_hartogs_parity_alternation` (`Theorem 1.3(a)`),
  - `fat_hartogs_measures_and_laurent_lattice` (`Theorem 1.3(b)`),
  - `fat_hartogs_unconditional_blowup_and_critical_orlicz` (`Theorem 1.3(c)`), and
  - `orlicz_to_lorentz_rearrangement_embedding` (`Theorem 1.4(b)`).
  These theorems construct the concrete boundary measures (`σ` on `bℍ`, `σ_{n, κ}` for both slice
  weights `κ ≡ 1` and Euclidean `(2n - 1)`-dimensional Hausdorff weights `κ = (√2, ..., √2, 1)` on
  `bℍ_n`, and both `dσ_{(k)}` and Euclidean `dℋ³|_{bℍ_{(k)}}` on `bℍ_{(k)}`), prove their mutual
  commensurability, characterize the complete `L²` Laurent lattices and pairwise angular
  orthogonality, establish the even/odd parity alternation against bulk Bergman ranges on `bℍ_{(k)}`
  and refute the naive `(2n - 1)` boundary heuristic on `bℍ_n` (`n ≥ 3`), compute exact rank-1
  singular projection norms and two-sided `|p_± - p|^{-β}` blow-up lower bounds (with exact
  asymptotic limits `(2/3)(7/6)^{2/3}` and `4^{-1/3}(2/3)(7/6)^{2/3}` on `bℍ`), prove outside-range
  `L^p` unboundedness, establish the Orlicz-to-Lorentz decreasing-rearrangement embedding, and
  construct explicit radial counterexample families `f_V` proving simultaneous unboundedness in
  `L^{p_-}`, `L^{p_-, ∞}`, `L¹`, and `L^{1, ∞}` for all `0 ≤ β ≤ β_crit`.

* **Conditional / operator-interface theorems:**
  - `hartogs2d_conditional_upper_bounds_and_lorentz_orlicz` (`Theorem 1.1(d)`),
  - `iterated_hartogs_conditional_upper_bounds` (`Theorem 1.2(d)`),
  - `fat_hartogs_conditional_upper_bounds` (`Theorem 1.3(d)`), and
  - `self_adjoint_duality_and_two_sided_marcinkiewicz` (`Theorem 1.4(a)`).
  The full multi-mode singular-integral Szegő projections `𝒮`, `𝒮_n`, and `𝒮_{(k)}^μ` (and their
  upper-endpoint weak-type `(p_+, p_+)` singular-integral / product Marcinkiewicz multiplier bounds:
  Choi and Koenig, *J. Geom. Anal.* **36** (2026), Art. 374, Theorem 1.1 on `bℍ`, the monoidal
  covering reduction on `bℍ_n`, and the residue-class / `k`-sheeted proper holomorphic covering
  reduction `Φ_k` on `bℍ_{(k)}`) are proved in full by hand in the accompanying paper, whereas in
  Lean 4 these four upper-bound theorems quantify over an abstract operator `S` on bounded
  measurable functions satisfying measurability (`hS_meas`), level-set truncation subadditivity
  (`hS_sub`), `L²` self-adjointness (`hS_symm`), `L²` contractivity (`hL2`), and upper-endpoint
  weak-type `(p_+, p_+)` (`hweak`). From those explicit interface hypotheses, Lean 4 deduces exact
  `L^p ↔ L^{p'}` norm duality, matching two-sided `|p_± - p|^{-β}` upper bounds across `(p_-, p_+)`
  without complex Riesz–Thorin interpolation, and Lorentz `L^{p_-, 1} → L^{p_-}` boundedness.
-/

noncomputable section

open Set Filter MeasureTheory Real intervalIntegral
open scoped ENNReal Topology ComplexConjugate

namespace HartogsSzegoParityStatements

/-! ## 1. Classical 2D Hartogs Triangle `bℍ ⊂ ℂ²` (`Theorem 1.1(a)–(d)`) -/

/-- **Theorem 1.1(a) — Unconditional Surface Mass, Critical Mode Moments, Angular Orthogonality,
and Radial Hölder Identity on `bℍ`:** -/
theorem hartogs2d_surface_mass_moments_and_orthogonality :
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       (x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let face1 : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ 2)))
    let face2 : Measure (ℂ × ℂ) :=
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    let sigma : Measure (ℂ × ℂ) := face1 + face2
    let phi0 : ℂ × ℂ → ℂ := fun z => 1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)
    sigma Set.univ = ENNReal.ofReal (10 * Real.pi ^ 2 / 3) ∧
    (∀ {q : ℝ},
      (1 ≤ q → q < 3 →
        ∫⁻ z, ‖phi0 z‖ₑ ^ q ∂sigma =
          ENNReal.ofReal ((4 * Real.pi ^ 2 / (6 * Real.pi ^ 2) ^ (q / 2)) *
            ((5 - q) / (2 * (3 - q))))) ∧
      (3 ≤ q → ∫⁻ z, ‖phi0 z‖ₑ ^ q ∂sigma = ⊤)) ∧
    (∀ {h : ℝ × ℝ → ℂ}, Measurable h → (∃ B : ℝ, ∀ p : ℝ × ℝ, ‖h p‖ ≤ B) →
      ∀ {m : ℕ} {k : ℤ}, -1 ≤ k → (m, k) ≠ (0, -1) →
        ∫ z, ((star z.2 / (‖z.2‖ : ℂ)) * h (‖z.1‖, ‖z.2‖)) *
          star (((z.1 / z.2) ^ m) * (z.2 ^ k)) ∂sigma = 0) ∧
    ((∀ {p : ℝ}, 3 / 2 < p →
        IntegrableOn (fun r : ℝ => r ^ ((1 - 2 / p) * (p / (p - 1)))) (Ioo (0 : ℝ) 1) ∧
          (∫ r in Ioo (0 : ℝ) 1, r ^ ((1 - 2 / p) * (p / (p - 1)))) =
            (p - 1) / (2 * p - 3)) ∧
      (∫ r in Ioo (0 : ℝ) 1, r ^ ((1 - 2 / (3 : ℝ)) * ((3 : ℝ) / ((3 : ℝ) - 1)))) = 2 / 3) := by
  refine ⟨HartogsSzegoParity.hartogs2dMeasure_univ,
    fun {q} => HartogsSzegoParity.lintegral_phi0Neg1_rpow (q := q),
    fun {_} hh hB {_ _} hk hne => HartogsSzegoParity.angular_orthogonality_zero_neg1 hh hB hk hne,
    HartogsSzegoParity.radial_holder_exponent_E2_from_E1⟩

/-- **Theorem 1.1(b) — Unconditional Exact Rank-1 Norm, Two-Sided Cube-Root Endpoint Constants,
and Outside-Range `L^p(bℍ)` Unboundedness:** -/
theorem hartogs2d_rank_one_blowup_and_asymptotic_constants :
    let IsBddMeas : (ℂ × ℂ → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ × ℂ, ‖f z‖ ≤ B
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       (x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let sigma : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ 2))) +
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    let phi0 : ℂ × ℂ → ℂ := fun z => 1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)
    let P0 : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ) := fun f z =>
      (∫ w, f w * star (phi0 w) ∂sigma) * phi0 z
    let normP0 : ℝ → ℝ := fun p =>
      let p' := p / (p - 1)
      (2 / 3 : ℝ) * ((5 - p) / (2 * (3 - p))) ^ (1 / p) * ((5 - p') / (2 * (3 - p'))) ^ (1 / p')
    let truncWitness : ℝ → ℝ → ℂ × ℂ → ℂ := fun p ε z =>
      if ε < ‖z.2‖ ∧ ‖z.2‖ ≤ 1 then
        phi0 z * ((‖phi0 z‖ ^ (p / (p - 1) - 2) : ℝ) : ℂ)
      else 0
    ((∀ {p : ℝ}, 2 ≤ p → p < 3 →
        (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) * (3 - p) ^ (-1 / 3 : ℝ) ≤ normP0 p) ∧
      (∀ {p : ℝ}, 3 / 2 < p → p ≤ 2 →
        (4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ) *
          (p - 3 / 2) ^ (-1 / 3 : ℝ) ≤ normP0 p) ∧
      Tendsto (fun p : ℝ => (3 - p) ^ (1 / 3 : ℝ) * normP0 p)
        (𝓝[<] 3) (𝓝 ((2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ))) ∧
      Tendsto (fun p : ℝ => (p - 3 / 2) ^ (1 / 3 : ℝ) * normP0 p)
        (𝓝[>] (3 / 2 : ℝ))
        (𝓝 ((4 : ℝ) ^ (-1 / 3 : ℝ) * (2 / 3 : ℝ) * (7 / 6 : ℝ) ^ (2 / 3 : ℝ)))) ∧
    (∀ {p : ℝ}, 3 / 2 < p → p < 3 →
      (∀ f, IsBddMeas f →
        eLpNorm (P0 f) (ENNReal.ofReal p) sigma ≤
          ENNReal.ofReal (normP0 p) * eLpNorm f (ENNReal.ofReal p) sigma) ∧
      (∀ {M : ℝ}, 0 ≤ M →
        (∀ ε ∈ Ioo (0 : ℝ) 1,
          eLpNorm (P0 (truncWitness p ε)) (ENNReal.ofReal p) sigma ≤
            ENNReal.ofReal M * eLpNorm (truncWitness p ε) (ENNReal.ofReal p) sigma) →
        normP0 p ≤ M)) ∧
    (∀ {p : ℝ}, 3 ≤ p →
      ∃ f : ℂ × ℂ → ℂ, IsBddMeas f ∧ eLpNorm (P0 f) (ENNReal.ofReal p) sigma = ⊤) ∧
    (∀ {p : ℝ}, 1 ≤ p → p ≤ 3 / 2 → ∀ M ≥ (0 : ℝ),
      ∃ f : ℂ × ℂ → ℂ, IsBddMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) sigma <
          eLpNorm (P0 f) (ENNReal.ofReal p) sigma) := by
  obtain ⟨h1, h2, h3⟩ := HartogsSzegoParity.rankOneP0_exact_norm_and_outside_blowup
  refine ⟨HartogsSzegoParity.hartogs2dRankOneNorm_global_and_limits, h1,
    fun {p} hp3 => ⟨fun z => if ‖z.2‖ = 1 then HartogsSzegoParity.phi0Neg1 z else 0, h2 hp3⟩, h3⟩

/-- **Theorem 1.1(c) — Unconditional Lorentz Radial Identity and Critical `β = 1 / 2` Zygmund–Orlicz
Counterexample on `bℍ`:** -/
theorem hartogs2d_lorentz_identity_and_critical_orlicz_counterexample :
    let IsBddMeas : (ℂ × ℂ → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ × ℂ, ‖f z‖ ≤ B
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       (x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let face1 : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ 2)))
    let face2 : Measure (ℂ × ℂ) :=
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    let sigma : Measure (ℂ × ℂ) := face1 + face2
    let phi0 : ℂ × ℂ → ℂ := fun z => 1 / (((Real.sqrt 6 * Real.pi : ℝ) : ℂ) * z.2)
    let P0 : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ) := fun f z =>
      (∫ w, f w * star (phi0 w) ∂sigma) * phi0 z
    let fOrlicz : ℝ → ℂ × ℂ → ℂ := fun V z =>
      let u := Real.log (1 / ‖z.2‖)
      let v := Real.log (1 + u)
      if ‖z.1‖ = ‖z.2‖ ∧ 0 < ‖z.2‖ ∧ ‖z.2‖ < 1 ∧ 0 < v ∧ v < V then
        (star z.2 / (‖z.2‖ : ℂ)) *
          ((‖z.2‖ ^ (-2 : ℝ) * (1 + u) ^ (-1 : ℝ) * (1 + v) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)
      else 0
    (∀ {g : ℝ → ℝ}, Measurable g → (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r) →
      (∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
        face1 {z : ℂ × ℂ | ‖z.2‖ < r} = ENNReal.ofReal (4 * Real.pi ^ 2 * r ^ 3 / 3)) ∧
      (∫⁻ t in Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3),
          ENNReal.ofReal (g ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * t ^ (-1 / 3 : ℝ))) =
        ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r * r) ∧
      (IntegrableOn (fun r : ℝ => g r * r) (Ioo (0 : ℝ) 1) →
        (∫ t in Ioo (0 : ℝ) (4 * Real.pi ^ 2 / 3),
            g ((3 * t / (4 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)) * t ^ (-1 / 3 : ℝ)) =
          (4 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) *
            ∫ r in Ioo (0 : ℝ) 1, g r * r)) ∧
    (∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ 1 / 2 →
      IsBddMeas (fOrlicz V) ∧
      (∫⁻ z, ENNReal.ofReal (‖fOrlicz V z‖ ^ (3 / 2 : ℝ) *
          (1 + Real.posLog ‖fOrlicz V z‖) ^ β) ∂sigma) ≤
        ENNReal.ofReal (32 * Real.pi ^ 2 * Real.sqrt 3) ∧
      ‖∫ z, fOrlicz V z * star (phi0 z) ∂sigma‖ =
        (16 * Real.pi / Real.sqrt 6) * ((1 + V) ^ (1 / 4 : ℝ) - 1)) ∧
    (∀ M > (0 : ℝ), ∃ V > (1 : ℝ),
      let Sf := P0 (fOrlicz V)
      (∃ t > (0 : ℝ),
        ENNReal.ofReal M < ENNReal.ofReal t * sigma {z | t < ‖Sf z‖} ∧
        ENNReal.ofReal M < ENNReal.ofReal (t ^ (3 / 2 : ℝ)) * sigma {z | t < ‖Sf z‖}) ∧
      ENNReal.ofReal M < eLpNorm Sf 1 sigma ∧
      ENNReal.ofReal M < eLpNorm Sf (ENNReal.ofReal (3 / 2 : ℝ)) sigma) := by
  exact ⟨fun hg hnn => HartogsSzegoParity.hartogs2d_lorentz_radial_identity hg hnn,
    HartogsSzegoParity.hartogs2d_orlicz_counterexample_fV.1,
    HartogsSzegoParity.hartogs2d_orlicz_counterexample_fV.2⟩

/-- **Theorem 1.1(d) — Conditional Two-Sided Cube-Root Upper Bounds and Lorentz `L^{3/2, 1} → L^{3/2}`
Bound on `bℍ` (from `L²` Contractivity + Choi–Koenig Weak-Type `(3, 3)`):** -/
theorem hartogs2d_conditional_upper_bounds_and_lorentz_orlicz
    (S : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ)) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) :
    let IsBddMeas : (ℂ × ℂ → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ × ℂ, ‖f z‖ ≤ B
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       (x.1 : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let sigma : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ 2))) +
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    (∀ f, IsBddMeas f → Measurable (S f)) →
    (∀ f, IsBddMeas f → ∀ t > (0 : ℝ), ∀ᵐ z ∂sigma,
      ‖S f z‖ ≤ ‖S ({w | t < ‖f w‖}.indicator f) z‖ + ‖S ({w | ‖f w‖ ≤ t}.indicator f) z‖) →
    (∀ f g, IsBddMeas f → IsBddMeas g →
      ∫ z, S f z * star (g z) ∂sigma = ∫ z, f z * star (S g z) ∂sigma) →
    (∀ g, IsBddMeas g → ∫⁻ z, ‖S g z‖ₑ ^ (2 : ℝ) ∂sigma ≤ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂sigma) →
    (∀ g, IsBddMeas g → ∀ t > (0 : ℝ),
      sigma {z | t < ‖S g z‖} ≤ ENNReal.ofReal (C₃ / t ^ (3 : ℝ)) * ∫⁻ z, ‖g z‖ₑ ^ (3 : ℝ) ∂sigma) →
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < 3 → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) sigma ≤
        ENNReal.ofReal (K_plus * (3 - p) ^ (-1 / 3 : ℝ)) * eLpNorm f (ENNReal.ofReal p) sigma) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, 3 / 2 < p → p ≤ 2 → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) sigma ≤
        ENNReal.ofReal (K_minus * (p - 3 / 2) ^ (-1 / 3 : ℝ)) * eLpNorm f (ENNReal.ofReal p) sigma) ∧
    (∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal (3 / 2 : ℝ)) sigma ≤
        ENNReal.ofReal (C₃ ^ (1 / 3 : ℝ)) *
          (ENNReal.ofReal (3 / 2 : ℝ) *
            ∫⁻ lam in Ioi (0 : ℝ), (sigma {z | lam < ‖f z‖}) ^ (2 / 3 : ℝ))) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(2 : ℝ))) (Ioi (0 : ℝ)) ↔ 1 / 2 < β) := by
  intro IsBddMeas cube paramE1 paramE2 sigma hS_meas hS_sub hS_symm hL2 hweak
  change ∀ f, HartogsSzegoParity.IsBoundedMeas f → Measurable (S f) at hS_meas
  have hsigma_eq : sigma = HartogsSzegoParity.hartogs2dMeasure := rfl
  rw [hsigma_eq] at hS_sub hS_symm hL2 hweak ⊢
  obtain ⟨_, ⟨K_plus, hKp, hup⟩, ⟨K_minus, hKm, hlo⟩⟩ :=
    HartogsSzegoParity.selfAdjoint_marcinkiewicz_two_sided_upper
      HartogsSzegoParity.hartogs2dMeasure S hS_meas hS_sub hS_symm hL2 (q := 3) (by norm_num) hC₃ hweak
  have hS_map : ∀ f, HartogsSzegoParity.IsBoundedMeas f →
      Measurable (S f) ∧ Integrable (S f) HartogsSzegoParity.hartogs2dMeasure := by
    intro f hf
    have hsm := hS_meas f hf
    refine ⟨hsm, ⟨hsm.aestronglyMeasurable, ?_⟩⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ z, ‖S f z‖ₑ ∂HartogsSzegoParity.hartogs2dMeasure
          = ∫⁻ z, ‖S f z‖ₑ * 1 ∂HartogsSzegoParity.hartogs2dMeasure := by simp
      _ ≤ (∫⁻ z, ‖S f z‖ₑ ^ (2 : ℝ) ∂HartogsSzegoParity.hartogs2dMeasure) ^ (1 / (2 : ℝ)) *
            (∫⁻ _z, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂HartogsSzegoParity.hartogs2dMeasure) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq2 hsm.eNorm.aemeasurable aemeasurable_const
      _ ≤ (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂HartogsSzegoParity.hartogs2dMeasure) ^ (1 / (2 : ℝ)) *
            (HartogsSzegoParity.hartogs2dMeasure Set.univ) ^ (1 / (2 : ℝ)) :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hL2 f hf) (by positivity))
            (ENNReal.rpow_le_rpow (by simp) (by positivity))
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (hf.lintegral_rpow_lt_top HartogsSzegoParity.hartogs2dMeasure (by norm_num)).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
            (measure_lt_top HartogsSzegoParity.hartogs2dMeasure Set.univ).ne)
  have hlor := HartogsSzegoParity.lorentz_duality_bound_of_weakType
    HartogsSzegoParity.hartogs2dMeasure S hS_map hS_symm (q := 3) (by norm_num) hC₃ hweak
  refine ⟨⟨K_plus, hKp, fun hp2 hp3 f hf => by simpa using hup hp2 hp3 f hf⟩,
    ⟨K_minus, hKm, fun {p} hp32 hp2 f hf => ?_⟩, fun f hf => ?_, fun {β} => ?_⟩
  · have hp' : (3 : ℝ) / ((3 : ℝ) - 1) < p := by linarith
    have h := hlo hp' hp2 f hf
    simpa [show (3 : ℝ) / ((3 : ℝ) - 1) = 3 / 2 by norm_num] using h
  · have h := hlor f hf
    simpa [show (3 : ℝ) / ((3 : ℝ) - 1) = 3 / 2 by norm_num,
      show ((3 : ℝ) - 1) / (3 : ℝ) = 2 / 3 by norm_num] using h
  · have h := HartogsSzegoParity.zygmund_orlicz_integrable_iff (q := 3) (β := β) (by norm_num)
    simpa [show ((3 : ℝ) - 1) = 2 by norm_num] using h

/-! ## 2. Higher-Dimensional Iterated Hartogs Triangles `bℍ_n ⊂ ℂ^n` (`Theorem 1.2(a)–(d)`) -/

/-- **Theorem 1.2(a) — Unconditional Exponents, Bulk Bergman Inclusion, Simultaneous Hardy/Muckenhoupt
Characterization, and Refutation of the Naive `(2n - 1)` Heuristic (`n ≥ 3`):** -/
theorem iterated_hartogs_exponents_and_naive_refutation :
    let pMinus : ℕ → ℝ := fun n => (2 * (n : ℝ) - 1) / (n : ℝ)
    let pPlus : ℕ → ℝ := fun n => (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)
    let blowupExp : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)
    let betaCrit : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (n : ℝ)
    (∀ {n : ℕ}, 2 ≤ n →
      (1 < pMinus n ∧ pMinus n < 2 ∧ 2 < pPlus n) ∧
      pMinus n = pPlus n / (pPlus n - 1) ∧
      1 / pPlus n = blowupExp n ∧
      (pMinus n - 1 = betaCrit n ∧ 1 / (pPlus n - 1) = betaCrit n) ∧
      (2 * (n : ℝ) / ((n : ℝ) + 1) < pMinus n ∧ pPlus n < 2 * (n : ℝ) / ((n : ℝ) - 1)) ∧
      (∀ {p : ℝ}, 1 < p →
        ((∀ m : Fin n, 1 ≤ m.1 → -1 < -(m.1 : ℝ) * (p - 2) ∧ -(m.1 : ℝ) * (p - 2) < p - 1) ↔
          (pMinus n < p ∧ p < pPlus n)))) ∧
    (pMinus 2 = 3 / 2 ∧ pPlus 2 = 3 ∧ blowupExp 2 = 1 / 3 ∧ betaCrit 2 = 1 / 2) ∧
    (∀ {n : ℕ}, 3 ≤ n →
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2) < pMinus n ∧ pPlus n < 2 * (n : ℝ) - 1) :=
  HartogsSzegoParity.iteratedHartogs_exponents_and_naive_refutation

/-- **Theorem 1.2(b) — Unconditional Boundary Measure Commensurability, Exact Multi-Radial Moments,
Complete Laurent Lattice `ℒ_n`, and `L^q` Divergence of `ψ_min^{(n)}` (`q ≥ p_+(n)`):** -/
theorem iterated_hartogs_measures_moments_and_laurent_lattice {n : ℕ} (hn : 2 ≤ n) :
    let pPlus : ℝ := (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)
    let kappaSlice : Fin n → ℝ := fun _ => 1
    let kappaEuclid : Fin n → ℝ := fun ℓ => if ℓ.1 + 1 < n then Real.sqrt 2 else 1
    let radMeas : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => volume.restrict (Ioo (0 : ℝ) 1)
    let angMeas : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n => volume.restrict (Ioo (-Real.pi) Real.pi)
    let faceRadius : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun ℓ r j =>
      ∏ m ∈ Finset.univ.filter (fun m : Fin n => j ≤ m), (if m = ℓ then 1 else r m)
    let paramFace : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℂ) := fun ℓ x j =>
      (faceRadius ℓ x.1 j : ℂ) * Complex.exp ((x.2 j : ℂ) * Complex.I)
    let faceWeight : (Fin n → ℝ) → Fin n → (Fin n → ℝ) → ℝ := fun κ ℓ r =>
      κ ℓ * ∏ m : Fin n,
        if m < ℓ then (r m) ^ (2 * m.1 + 1)
        else if ℓ < m then (r m) ^ (2 * m.1)
        else 1
    let sigmaIter : (Fin n → ℝ) → Measure (Fin n → ℂ) := fun κ =>
      ∑ ℓ : Fin n, Measure.map (paramFace ℓ)
        ((radMeas.prod angMeas).withDensity (fun x => ENNReal.ofReal (faceWeight κ ℓ x.1)))
    let monomial : (Fin n → ℤ) → (Fin n → ℂ) → ℂ := fun α z => ∏ j : Fin n, (z j) ^ (α j)
    let psiMin : (Fin n → ℂ) → ℂ := monomial (fun j => if j.1 = 0 then 0 else -1)
    (sigmaIter kappaSlice ≤ sigmaIter kappaEuclid ∧
      sigmaIter kappaEuclid ≤ ENNReal.ofReal (Real.sqrt 2) • sigmaIter kappaSlice) ∧
    (∀ {κ : Fin n → ℝ}, (∀ ℓ : Fin n, 0 < κ ℓ) →
      (∀ β : Fin n → ℝ,
        let B : Fin n → ℝ := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), β j
        (∫⁻ z, ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (β j)) ∂(sigmaIter κ) < ⊤ ↔
          ((∀ j : Fin n, j.1 = 0 → β j + 2 > 0) ∧
            ∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0)) ∧
        (((∀ j : Fin n, j.1 = 0 → β j + 2 > 0) ∧
            ∀ m : Fin n, 1 ≤ m.1 → B m + 2 * (m.1 : ℝ) + 1 > 0) →
          ∫⁻ z, ENNReal.ofReal (∏ j : Fin n, ‖z j‖ ^ (β j)) ∂(sigmaIter κ) =
            ENNReal.ofReal ((2 * Real.pi) ^ n *
              ∑ ℓ : Fin n, κ ℓ *
                ∏ m : Fin n,
                  if m < ℓ then 1 / (B m + 2 * (m.1 : ℝ) + 2)
                  else if ℓ < m then 1 / (B m + 2 * (m.1 : ℝ) + 1)
                  else 1))) ∧
      (∀ α : Fin n → ℤ,
        ∫⁻ z, ‖monomial α z‖ₑ ^ (2 : ℝ) ∂(sigmaIter κ) < ⊤ ↔
          ((∀ j : Fin n, j.1 = 0 → 0 ≤ α j) ∧
            ∀ m : Fin n, 1 ≤ m.1 →
              -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α j)) ∧
      (∀ {α₁ α₂ : Fin n → ℤ},
        ((∀ j : Fin n, j.1 = 0 → 0 ≤ α₁ j) ∧
          ∀ m : Fin n, 1 ≤ m.1 →
            -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α₁ j) →
        ((∀ j : Fin n, j.1 = 0 → 0 ≤ α₂ j) ∧
          ∀ m : Fin n, 1 ≤ m.1 →
            -(m.1 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ m), α₂ j) →
        α₁ ≠ α₂ →
        ∫ z, monomial α₁ z * star (monomial α₂ z) ∂(sigmaIter κ) = 0) ∧
      (0 < ∫⁻ z, ‖psiMin z‖ₑ ^ (2 : ℝ) ∂(sigmaIter κ) ∧
        ∫⁻ z, ‖psiMin z‖ₑ ^ (2 : ℝ) ∂(sigmaIter κ) < ⊤ ∧
        (∀ {q : ℝ}, pPlus ≤ q → ∫⁻ z, ‖psiMin z‖ₑ ^ q ∂(sigmaIter κ) = ⊤))) := by
  refine ⟨HartogsSzegoParity.iteratedHartogs_measure_commensurable n, fun {κ} hκ => ?_⟩
  obtain ⟨hlat, horth, hpsi⟩ :=
    HartogsSzegoParity.iteratedHartogs_laurent_lattice_and_orthogonality hn hκ
  have hj0_iff_real : ∀ β : Fin n → ℝ,
      (β ⟨0, by omega⟩ + 2 > 0) ↔ (∀ j : Fin n, j.1 = 0 → β j + 2 > 0) :=
    fun β => ⟨fun h j hj => by
      have hjeq : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj.symm
      rwa [← hjeq], fun h => h ⟨0, by omega⟩ rfl⟩
  have hj0_iff_int : ∀ α : Fin n → ℤ,
      (0 ≤ α ⟨0, by omega⟩) ↔ (∀ j : Fin n, j.1 = 0 → 0 ≤ α j) :=
    fun α => ⟨fun h j hj => by
      have hjeq : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj.symm
      rwa [← hjeq], fun h => h ⟨0, by omega⟩ rfl⟩
  refine ⟨fun β => ?_, fun α => ?_, fun {α₁ α₂} h₁ h₂ hne => ?_, hpsi⟩
  · obtain ⟨hm1, hm2⟩ := HartogsSzegoParity.iteratedHartogs_moment_iff_and_formula hn hκ β
    exact ⟨hm1.trans (and_congr_left' (hj0_iff_real β)),
      fun h => hm2 ⟨(hj0_iff_real β).mpr h.1, h.2⟩⟩
  · exact (hlat α).trans (and_congr_left' (hj0_iff_int α))
  · exact horth ⟨(hj0_iff_int α₁).mpr h₁.1, h₁.2⟩ ⟨(hj0_iff_int α₂).mpr h₂.1, h₂.2⟩ hne

/-- **Theorem 1.2(c) — Unconditional Two-Sided `|p_±(n) - p|^{-(n-1)/(2n-1)}` Blow-Up, Outside-Range
Divergence, and Critical Orlicz `β_crit(n) = (n - 1) / n` Failure on `bℍ_n`:** -/
theorem iterated_hartogs_unconditional_blowup_and_critical_orlicz {n : ℕ} (hn : 2 ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ ℓ : Fin n, 0 < κ ℓ) :
    let IsBddMeas : ((Fin n → ℂ) → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ B
    let pMinus : ℝ := (2 * (n : ℝ) - 1) / (n : ℝ)
    let pPlus : ℝ := (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)
    let blowupExp : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)
    let betaCrit : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    let radMeas : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => volume.restrict (Ioo (0 : ℝ) 1)
    let angMeas : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n => volume.restrict (Ioo (-Real.pi) Real.pi)
    let faceRadius : Fin n → (Fin n → ℝ) → Fin n → ℝ := fun ℓ r j =>
      ∏ m ∈ Finset.univ.filter (fun m : Fin n => j ≤ m), (if m = ℓ then 1 else r m)
    let paramFace : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin n → ℂ) := fun ℓ x j =>
      (faceRadius ℓ x.1 j : ℂ) * Complex.exp ((x.2 j : ℂ) * Complex.I)
    let faceWeight : Fin n → (Fin n → ℝ) → ℝ := fun ℓ r =>
      κ ℓ * ∏ m : Fin n,
        if m < ℓ then (r m) ^ (2 * m.1 + 1)
        else if ℓ < m then (r m) ^ (2 * m.1)
        else 1
    let mu : Measure (Fin n → ℂ) :=
      ∑ ℓ : Fin n, Measure.map (paramFace ℓ)
        ((radMeas.prod angMeas).withDensity (fun x => ENNReal.ofReal (faceWeight ℓ x.1)))
    let psiMin : (Fin n → ℂ) → ℂ := fun z => ∏ j : Fin n, (z j) ^ (if j.1 = 0 then (0 : ℤ) else -1)
    let phiMin : (Fin n → ℂ) → ℂ := fun z =>
      (((∫⁻ w, ‖psiMin w‖ₑ ^ (2 : ℝ) ∂mu).toReal ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * psiMin z
    let PMin : ((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ) := fun f z =>
      (∫ w, f w * star (phiMin w) ∂mu) * phiMin z
    (∫⁻ z, ‖phiMin z‖ₑ ^ (2 : ℝ) ∂mu = 1 ∧
      (∀ f g, IsBddMeas f → IsBddMeas g →
        ∫ z, PMin f z * star (g z) ∂mu = ∫ z, f z * star (PMin g z) ∂mu) ∧
      (∀ f, IsBddMeas f → ∫⁻ z, ‖PMin f z‖ₑ ^ (2 : ℝ) ∂mu ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂mu)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < pPlus →
      ∃ f : (Fin n → ℂ) → ℂ, IsBddMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) mu ∧
        ENNReal.ofReal (c_plus * (pPlus - p) ^ (-blowupExp)) * eLpNorm f (ENNReal.ofReal p) mu ≤
          eLpNorm (PMin f) (ENNReal.ofReal p) mu) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, pMinus < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBddMeas f →
        eLpNorm (PMin f) (ENNReal.ofReal p) mu ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) mu) →
      c_minus * (p - pMinus) ^ (-blowupExp) ≤ M) ∧
    (∃ f_top : (Fin n → ℂ) → ℂ, ∀ {p : ℝ}, pPlus ≤ p →
      IsBddMeas f_top ∧ eLpNorm (PMin f_top) (ENNReal.ofReal p) mu = ⊤) ∧
    (∃ f_orl : ℝ → (Fin n → ℂ) → ℂ,
      (∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ betaCrit →
        IsBddMeas (f_orl V) ∧
        (∫⁻ z, ENNReal.ofReal (‖f_orl V z‖ ^ pMinus *
            (1 + Real.posLog ‖f_orl V z‖) ^ β) ∂mu) ≤ ENNReal.ofReal C_orl) ∧
      (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
        (∃ t > (0 : ℝ),
          ENNReal.ofReal M < ENNReal.ofReal t * mu {z | t < ‖PMin (f_orl V) z‖} ∧
          ENNReal.ofReal M < ENNReal.ofReal (t ^ pMinus) * mu {z | t < ‖PMin (f_orl V) z‖}) ∧
        ENNReal.ofReal M < eLpNorm (PMin (f_orl V)) 1 mu ∧
        ENNReal.ofReal M < eLpNorm (PMin (f_orl V)) (ENNReal.ofReal pMinus) mu)) ∧
    (∀ {p M : ℝ}, 1 ≤ p → p ≤ pMinus → 0 ≤ M →
      ∃ f : (Fin n → ℂ) → ℂ, IsBddMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) mu <
          eLpNorm (PMin f) (ENNReal.ofReal p) mu) := by
  obtain ⟨hc1, hc2, hc3, hc4, ⟨horl1, horl2, hunb⟩⟩ :=
    HartogsSzegoParity.iteratedRankOnePMin_unconditional_endpoints hn hκ
  exact ⟨hc1, hc2, hc3, ⟨HartogsSzegoParity.iteratedTopWitness n, hc4⟩,
    ⟨HartogsSzegoParity.iteratedOrliczWitness n, horl1, horl2⟩, hunb⟩

/-- **Theorem 1.2(d) — Conditional Two-Sided `|p_±(n) - p|^{-(n-1)/(2n-1)}` Upper Bounds and Lorentz
`L^{p_-(n), 1} → L^{p_-(n)}` Bound on `bℍ_n`:** -/
theorem iterated_hartogs_conditional_upper_bounds {n : ℕ} (hn : 2 ≤ n)
    (mu : Measure (Fin n → ℂ)) [IsFiniteMeasure mu]
    (S : ((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ)) {C_n : ℝ} (hC : 0 ≤ C_n) :
    let IsBddMeas : ((Fin n → ℂ) → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Fin n → ℂ, ‖f z‖ ≤ B
    let pMinus : ℝ := (2 * (n : ℝ) - 1) / (n : ℝ)
    let pPlus : ℝ := (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)
    let blowupExp : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)
    let betaCrit : ℝ := ((n : ℝ) - 1) / (n : ℝ)
    (∀ f, IsBddMeas f → Measurable (S f)) →
    (∀ f, IsBddMeas f → ∀ t > (0 : ℝ), ∀ᵐ z ∂mu,
      ‖S f z‖ ≤ ‖S ({w | t < ‖f w‖}.indicator f) z‖ + ‖S ({w | ‖f w‖ ≤ t}.indicator f) z‖) →
    (∀ f g, IsBddMeas f → IsBddMeas g →
      ∫ z, S f z * star (g z) ∂mu = ∫ z, f z * star (S g z) ∂mu) →
    (∀ g, IsBddMeas g → ∫⁻ z, ‖S g z‖ₑ ^ (2 : ℝ) ∂mu ≤ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂mu) →
    (∀ g, IsBddMeas g → ∀ t > (0 : ℝ),
      mu {z | t < ‖S g z‖} ≤ ENNReal.ofReal (C_n / t ^ pPlus) * ∫⁻ z, ‖g z‖ₑ ^ pPlus ∂mu) →
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < pPlus → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_plus * (pPlus - p) ^ (-blowupExp)) * eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, pMinus < p → p ≤ 2 → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_minus * (p - pMinus) ^ (-blowupExp)) * eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal pMinus) mu ≤
        ENNReal.ofReal (C_n ^ blowupExp) *
          (ENNReal.ofReal pMinus *
            ∫⁻ lam in Ioi (0 : ℝ),
              (mu {z | lam < ‖f z‖}) ^ ((n : ℝ) / (2 * (n : ℝ) - 1)))) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(pPlus - 1))) (Ioi (0 : ℝ)) ↔
      betaCrit < β) := by
  intro IsBddMeas pMinus pPlus blowupExp betaCrit hS_meas hS_sub hS_symm hL2 hweak
  exact HartogsSzegoParity.iteratedHartogs_upper_bounds_of_weakType hn mu S
    hS_meas hS_sub hS_symm hL2 hC hweak

/-! ## 3. Fat Hartogs Triangles `bℍ_{(k)} ⊂ ℂ²` and Parity Alternation (`Theorem 1.3(a)–(d)`) -/

/-- **Theorem 1.3(a) — Unconditional Even/Odd Parity Alternation Between Boundary Szegő and Bulk
Bergman `L^p` Ranges on Fat Hartogs Triangles `bℍ_{(k)}`:** -/
theorem fat_hartogs_parity_alternation :
    let m_k : ℕ → ℕ := fun k => (k + 1) / 2
    let pMinus : ℕ → ℝ := fun k => ((k : ℝ) + 2) / ((k : ℝ) + 2 - (m_k k : ℝ))
    let pPlus : ℕ → ℝ := fun k => ((k : ℝ) + 2) / (m_k k : ℝ)
    let betaCrit : ℕ → ℝ := fun k => (m_k k : ℝ) / ((k : ℝ) + 2 - (m_k k : ℝ))
    (∀ {k : ℕ}, 1 ≤ k →
      (1 < pMinus k ∧ pMinus k < 2) ∧ 2 < pPlus k ∧
      pMinus k = pPlus k / (pPlus k - 1) ∧ betaCrit k = 1 / (pPlus k - 1)) ∧
    (∀ {k : ℕ}, 1 ≤ k → Odd k →
      pMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 3) ∧
      pPlus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 1) ∧
      (2 * (k : ℝ) + 2) / ((k : ℝ) + 2) < pMinus k ∧
      pPlus k < (2 * (k : ℝ) + 2) / (k : ℝ)) ∧
    (∀ {k : ℕ}, 2 ≤ k → Even k →
      pMinus k = (2 * (k : ℝ) + 4) / ((k : ℝ) + 4) ∧
      pPlus k = (2 * (k : ℝ) + 4) / (k : ℝ) ∧
      pMinus k < (2 * (k : ℝ) + 2) / ((k : ℝ) + 2) ∧
      (2 * (k : ℝ) + 2) / (k : ℝ) < pPlus k) ∧
    (pMinus 1 = 3 / 2 ∧ pPlus 1 = 3 ∧
      pMinus 2 = 4 / 3 ∧ pPlus 2 = 4 ∧
      pMinus 2 < pMinus 1 ∧ pPlus 1 < pPlus 2) :=
  ⟨fun hk => HartogsSzegoParity.fatExponents_basic hk,
    HartogsSzegoParity.fatHartogs_parity_alternation.1,
    HartogsSzegoParity.fatHartogs_parity_alternation.2.1,
    HartogsSzegoParity.fatHartogs_parity_alternation.2.2⟩

/-- **Theorem 1.3(b) — Unconditional Commensurability of `dσ_{(k)}` and Euclidean `dℋ³`, Complete
Laurent Lattice `ℒ_{(k)}`, Pairwise Orthogonality, and Expulsion of `z₂⁻¹` (`k ≥ 2`):** -/
theorem fat_hartogs_measures_and_laurent_lattice {k : ℕ} (hk : 1 ≤ k) :
    let m_k : ℕ := (k + 1) / 2
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       ((x.1 ^ k : ℝ) : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let face2 : Measure (ℂ × ℂ) :=
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    let sigmaFat : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ (k + 1)))) +
      face2
    let hausdorffFat : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity
        (fun x => ENNReal.ofReal (x.1 ^ (k + 1) * Real.sqrt (1 + (k : ℝ) ^ 2 * x.1 ^ (2 * (k - 1)))))) +
      face2
    let monomial : ℕ → ℤ → ℂ × ℂ → ℂ := fun m n z => z.1 ^ m * z.2 ^ n
    (sigmaFat ≤ hausdorffFat ∧
      hausdorffFat ≤ ENNReal.ofReal (Real.sqrt (1 + (k : ℝ) ^ 2)) • sigmaFat) ∧
    (∀ (m : ℕ) (n : ℤ),
      (∫⁻ z, ‖monomial m n z‖ₑ ^ (2 : ℝ) ∂sigmaFat < ⊤ ↔ -((m_k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n) ∧
      (∫⁻ z, ‖monomial m n z‖ₑ ^ (2 : ℝ) ∂hausdorffFat < ⊤ ↔ -((m_k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n) ∧
      (-((m_k : ℤ)) ≤ (m : ℤ) + (k : ℤ) * n →
        ∫⁻ z, ‖monomial m n z‖ₑ ^ (2 : ℝ) ∂sigmaFat =
          ENNReal.ofReal (4 * Real.pi ^ 2 *
            (1 / (2 * (m : ℝ) + 2 * (k : ℝ) * (n : ℝ) + (k : ℝ) + 2) +
              1 / (2 * (m : ℝ) + 2))))) ∧
    (∀ {m₁ m₂ : ℕ} {n₁ n₂ : ℤ},
      -((m_k : ℤ)) ≤ (m₁ : ℤ) + (k : ℤ) * n₁ →
      -((m_k : ℤ)) ≤ (m₂ : ℤ) + (k : ℤ) * n₂ →
      (m₁, n₁) ≠ (m₂, n₂) →
      ∫ z, monomial m₁ n₁ z * star (monomial m₂ n₂ z) ∂sigmaFat = 0 ∧
      ∫ z, monomial m₁ n₁ z * star (monomial m₂ n₂ z) ∂hausdorffFat = 0) ∧
    (((k / 2 : ℕ) : ℤ) + (k : ℤ) * (-1) = -((m_k : ℤ)) ∧
      0 < ∫⁻ z, ‖monomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂sigmaFat ∧
      ∫⁻ z, ‖monomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂sigmaFat < ⊤ ∧
      ∫⁻ z, ‖monomial (k / 2) (-1) z‖ₑ ^ (2 : ℝ) ∂hausdorffFat < ⊤) ∧
    (2 ≤ k →
      ∫⁻ z, ‖monomial 0 (-1) z‖ₑ ^ (2 : ℝ) ∂sigmaFat = ⊤ ∧
      ∫⁻ z, ‖monomial 0 (-1) z‖ₑ ^ (2 : ℝ) ∂hausdorffFat = ⊤) := by
  obtain ⟨hl1, hl2, hl3⟩ := HartogsSzegoParity.fatHartogs_laurent_lattice_iff_and_norms hk
  exact ⟨HartogsSzegoParity.fatHartogs_measure_commensurable k, hl1,
    fun hm₁ hm₂ hne => HartogsSzegoParity.fatHartogs_monomial_orthogonal hk hm₁ hm₂ hne, hl2, hl3⟩

/-- **Theorem 1.3(c) — Unconditional Two-Sided `|p_±(k) - p|^{-m_k/(k+2)}` Blow-Up, Outside-Range
Divergence, and Critical Orlicz `β_crit(k) = m_k / (k + 2 - m_k)` Failure on `bℍ_{(k)}`:** -/
theorem fat_hartogs_unconditional_blowup_and_critical_orlicz {k : ℕ} (hk : 1 ≤ k)
    (mu : Measure (ℂ × ℂ)) [IsFiniteMeasure mu] {A_mu : ℝ} (hA : 1 ≤ A_mu) :
    let IsBddMeas : (ℂ × ℂ → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ × ℂ, ‖f z‖ ≤ B
    let m_k : ℕ := (k + 1) / 2
    let pMinus : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 2 - (m_k : ℝ))
    let pPlus : ℝ := ((k : ℝ) + 2) / (m_k : ℝ)
    let betaCrit : ℝ := (m_k : ℝ) / ((k : ℝ) + 2 - (m_k : ℝ))
    let cube : Set (ℝ × ℝ × ℝ) :=
      Ioo (0 : ℝ) 1 ×ˢ (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let paramE1 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       ((x.1 ^ k : ℝ) : ℂ) * Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let paramE2 : ℝ × ℝ × ℝ → ℂ × ℂ := fun x =>
      ((x.1 : ℂ) * Complex.exp ((x.2.1 : ℂ) * Complex.I),
       Complex.exp ((x.2.2 : ℂ) * Complex.I))
    let sigmaFat : Measure (ℂ × ℂ) :=
      Measure.map paramE1 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal (x.1 ^ (k + 1)))) +
      Measure.map paramE2 ((volume.restrict cube).withDensity (fun x => ENNReal.ofReal x.1))
    let psiMin : ℂ × ℂ → ℂ := fun z => z.1 ^ (k / 2) * z.2 ^ (-1 : ℤ)
    let phiMin : ℂ × ℂ → ℂ := fun z =>
      (((∫⁻ w, ‖psiMin w‖ₑ ^ (2 : ℝ) ∂mu).toReal ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * psiMin z
    let PMin : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ) := fun f z =>
      (∫ w, f w * star (phiMin w) ∂mu) * phiMin z
    sigmaFat ≤ mu → mu ≤ ENNReal.ofReal A_mu • sigmaFat →
    (∫⁻ z, ‖phiMin z‖ₑ ^ (2 : ℝ) ∂mu = 1 ∧
      (∀ f g, IsBddMeas f → IsBddMeas g →
        ∫ z, PMin f z * star (g z) ∂mu = ∫ z, f z * star (PMin g z) ∂mu) ∧
      (∀ f, IsBddMeas f → ∫⁻ z, ‖PMin f z‖ₑ ^ (2 : ℝ) ∂mu ≤ ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂mu)) ∧
    (∃ c_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < pPlus →
      ∃ f : ℂ × ℂ → ℂ, IsBddMeas f ∧ 0 < eLpNorm f (ENNReal.ofReal p) mu ∧
        ENNReal.ofReal (c_plus * (pPlus - p) ^ (-(m_k : ℝ) / ((k : ℝ) + 2))) *
            eLpNorm f (ENNReal.ofReal p) mu ≤
          eLpNorm (PMin f) (ENNReal.ofReal p) mu) ∧
    (∃ c_minus > (0 : ℝ), ∀ {p M : ℝ}, pMinus < p → p ≤ 2 → 0 ≤ M →
      (∀ f, IsBddMeas f →
        eLpNorm (PMin f) (ENNReal.ofReal p) mu ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) mu) →
      c_minus * (p - pMinus) ^ (-(m_k : ℝ) / ((k : ℝ) + 2)) ≤ M) ∧
    (∃ f_top : ℂ × ℂ → ℂ, ∀ {p : ℝ}, pPlus ≤ p →
      IsBddMeas f_top ∧ eLpNorm (PMin f_top) (ENNReal.ofReal p) mu = ⊤) ∧
    (∃ f_orl : ℝ → ℂ × ℂ → ℂ,
      (∃ C_orl > (0 : ℝ), ∀ {V β : ℝ}, 1 < V → 0 ≤ β → β ≤ betaCrit →
        IsBddMeas (f_orl V) ∧
        (∫⁻ z, ENNReal.ofReal (‖f_orl V z‖ ^ pMinus *
            (1 + Real.posLog ‖f_orl V z‖) ^ β) ∂mu) ≤ ENNReal.ofReal C_orl) ∧
      (∀ M ≥ (0 : ℝ), ∃ V > (1 : ℝ),
        (∃ t > (0 : ℝ),
          ENNReal.ofReal M < ENNReal.ofReal t * mu {z | t < ‖PMin (f_orl V) z‖} ∧
          ENNReal.ofReal M < ENNReal.ofReal (t ^ pMinus) * mu {z | t < ‖PMin (f_orl V) z‖}) ∧
        ENNReal.ofReal M < eLpNorm (PMin (f_orl V)) 1 mu ∧
        ENNReal.ofReal M < eLpNorm (PMin (f_orl V)) (ENNReal.ofReal pMinus) mu)) ∧
    (∀ {p M : ℝ}, 1 ≤ p → p ≤ pMinus → 0 ≤ M →
      ∃ f : ℂ × ℂ → ℂ, IsBddMeas f ∧
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) mu <
          eLpNorm (PMin f) (ENNReal.ofReal p) mu) := by
  intro IsBddMeas m_k pMinus pPlus betaCrit cube paramE1 paramE2 sigmaFat psiMin phiMin PMin hlo hhi
  obtain ⟨hc1, hc2, hc3, hc4, ⟨horl1, horl2, hunb⟩⟩ :=
    HartogsSzegoParity.fatRankOnePMin_unconditional_endpoints hk mu hA hlo hhi
  exact ⟨hc1, hc2, hc3, ⟨HartogsSzegoParity.fatTopWitness k, hc4⟩,
    ⟨HartogsSzegoParity.fatOrliczWitness k, horl1, horl2⟩, hunb⟩

/-- **Theorem 1.3(d) — Conditional Two-Sided `|p_±(k) - p|^{-m_k/(k+2)}` Upper Bounds and Lorentz
`L^{p_-(k), 1} → L^{p_-(k)}` Bound on `bℍ_{(k)}`:** -/
theorem fat_hartogs_conditional_upper_bounds {k : ℕ} (hk : 1 ≤ k)
    (mu : Measure (ℂ × ℂ)) [IsFiniteMeasure mu]
    (S : (ℂ × ℂ → ℂ) → (ℂ × ℂ → ℂ)) {C_k : ℝ} (hC : 0 ≤ C_k) :
    let IsBddMeas : (ℂ × ℂ → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ × ℂ, ‖f z‖ ≤ B
    let m_k : ℕ := (k + 1) / 2
    let pMinus : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 2 - (m_k : ℝ))
    let pPlus : ℝ := ((k : ℝ) + 2) / (m_k : ℝ)
    let betaCrit : ℝ := (m_k : ℝ) / ((k : ℝ) + 2 - (m_k : ℝ))
    (∀ f, IsBddMeas f → Measurable (S f)) →
    (∀ f, IsBddMeas f → ∀ t > (0 : ℝ), ∀ᵐ z ∂mu,
      ‖S f z‖ ≤ ‖S ({w | t < ‖f w‖}.indicator f) z‖ + ‖S ({w | ‖f w‖ ≤ t}.indicator f) z‖) →
    (∀ f g, IsBddMeas f → IsBddMeas g →
      ∫ z, S f z * star (g z) ∂mu = ∫ z, f z * star (S g z) ∂mu) →
    (∀ g, IsBddMeas g → ∫⁻ z, ‖S g z‖ₑ ^ (2 : ℝ) ∂mu ≤ ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂mu) →
    (∀ g, IsBddMeas g → ∀ t > (0 : ℝ),
      mu {z | t < ‖S g z‖} ≤ ENNReal.ofReal (C_k / t ^ pPlus) * ∫⁻ z, ‖g z‖ₑ ^ pPlus ∂mu) →
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < pPlus → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_plus * (pPlus - p) ^ (-(m_k : ℝ) / ((k : ℝ) + 2))) *
          eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, pMinus < p → p ≤ 2 → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_minus * (p - pMinus) ^ (-(m_k : ℝ) / ((k : ℝ) + 2))) *
          eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal pMinus) mu ≤
        ENNReal.ofReal (C_k ^ ((m_k : ℝ) / ((k : ℝ) + 2))) *
          (ENNReal.ofReal pMinus *
            ∫⁻ lam in Ioi (0 : ℝ),
              (mu {z | lam < ‖f z‖}) ^ (((k : ℝ) + 2 - (m_k : ℝ)) / ((k : ℝ) + 2)))) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(pPlus - 1))) (Ioi (0 : ℝ)) ↔
      betaCrit < β) := by
  intro IsBddMeas m_k pMinus pPlus betaCrit hS_meas hS_sub hS_symm hL2 hweak
  exact HartogsSzegoParity.fatHartogs_upper_bounds_of_weakType hk mu S
    hS_meas hS_sub hS_symm hL2 hC hweak

/-! ## 4. General Self-Adjoint Marcinkiewicz Duality & Orlicz-to-Lorentz Core (`Theorem 1.4(a)–(b)`) -/

/-- **Theorem 1.4(a) — Abstract Self-Adjoint `L^p ↔ L^{p'}` Norm Duality, Two-Sided `(q - p)^{-1/q}`
Marcinkiewicz Synthesis Without Riesz–Thorin Interpolation, and Lorentz `L^{q', 1} → L^{q'}` Bound:** -/
theorem self_adjoint_duality_and_two_sided_marcinkiewicz {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (S : (X → ℂ) → (X → ℂ))
    {q C_q : ℝ} (hq : 2 < q) (hC : 0 ≤ C_q) :
    let IsBddMeas : (X → ℂ) → Prop := fun f =>
      Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ‖f x‖ ≤ B
    (∀ f, IsBddMeas f → Measurable (S f)) →
    (∀ f, IsBddMeas f → ∀ t > (0 : ℝ), ∀ᵐ x ∂mu,
      ‖S f x‖ ≤ ‖S ({y | t < ‖f y‖}.indicator f) x‖ + ‖S ({y | ‖f y‖ ≤ t}.indicator f) x‖) →
    (∀ f g, IsBddMeas f → IsBddMeas g →
      ∫ x, S f x * star (g x) ∂mu = ∫ x, f x * star (S g x) ∂mu) →
    (∀ g, IsBddMeas g → ∫⁻ x, ‖S g x‖ₑ ^ (2 : ℝ) ∂mu ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂mu) →
    (∀ g, IsBddMeas g → ∀ t > (0 : ℝ),
      mu {x | t < ‖S g x‖} ≤ ENNReal.ofReal (C_q / t ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂mu) →
    (∀ {p M : ℝ}, 1 < p → 0 ≤ M →
      ((∀ f, IsBddMeas f →
          eLpNorm (S f) (ENNReal.ofReal p) mu ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) mu) ↔
        (∀ g, IsBddMeas g →
          eLpNorm (S g) (ENNReal.ofReal (p / (p - 1))) mu ≤
            ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal (p / (p - 1))) mu))) ∧
    (∀ {p : ℝ}, 2 < p → p < q → ∀ f, IsBddMeas f →
      ∫⁻ x, ‖S f x‖ₑ ^ p ∂mu ≤
        ENNReal.ofReal (4 * p / (p - 2) + 2 ^ q * p * C_q / (q - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂mu) ∧
    (∃ K_plus > (0 : ℝ), ∀ {p : ℝ}, 2 ≤ p → p < q → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_plus * (q - p) ^ (-1 / q)) * eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∃ K_minus > (0 : ℝ), ∀ {p : ℝ}, q / (q - 1) < p → p ≤ 2 → ∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal p) mu ≤
        ENNReal.ofReal (K_minus * (p - q / (q - 1)) ^ (-1 / q)) *
          eLpNorm f (ENNReal.ofReal p) mu) ∧
    (∀ f, IsBddMeas f →
      eLpNorm (S f) (ENNReal.ofReal (q / (q - 1))) mu ≤
        ENNReal.ofReal (C_q ^ (1 / q)) *
          (ENNReal.ofReal (q / (q - 1)) *
            ∫⁻ lam in Ioi (0 : ℝ), (mu {x | lam < ‖f x‖}) ^ ((q - 1) / q))) := by
  intro IsBddMeas hS_meas hS_sub hS_symm hL2 hweak
  change ∀ f, HartogsSzegoParity.IsBoundedMeas f → Measurable (S f) at hS_meas
  have hS_map : ∀ f, HartogsSzegoParity.IsBoundedMeas f → Measurable (S f) ∧ Integrable (S f) mu := by
    intro f hf
    have hsm := hS_meas f hf
    refine ⟨hsm, ⟨hsm.aestronglyMeasurable, ?_⟩⟩
    rw [hasFiniteIntegral_def]
    have hpq2 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    calc
      ∫⁻ x, ‖S f x‖ₑ ∂mu = ∫⁻ x, ‖S f x‖ₑ * 1 ∂mu := by simp
      _ ≤ (∫⁻ x, ‖S f x‖ₑ ^ (2 : ℝ) ∂mu) ^ (1 / (2 : ℝ)) *
            (∫⁻ _x, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂mu) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq mu hpq2 hsm.eNorm.aemeasurable aemeasurable_const
      _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂mu) ^ (1 / (2 : ℝ)) * (mu Set.univ) ^ (1 / (2 : ℝ)) :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hL2 f hf) (by positivity))
            (ENNReal.rpow_le_rpow (by simp) (by positivity))
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf.lintegral_rpow_lt_top mu (by norm_num)).ne)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top mu Set.univ).ne)
  obtain ⟨hmarc, hup, hlo⟩ :=
    HartogsSzegoParity.selfAdjoint_marcinkiewicz_two_sided_upper mu S hS_meas hS_sub hS_symm hL2 hq hC hweak
  exact ⟨fun hp hM => HartogsSzegoParity.selfAdjoint_lp_duality_iff mu S hS_map hS_symm hp hM,
    hmarc, hup, hlo,
    HartogsSzegoParity.lorentz_duality_bound_of_weakType mu S hS_map hS_symm (by linarith) hC hweak⟩

/-- **Theorem 1.4(b) — Unconditional Orlicz-to-Lorentz Rearrangement Embedding and Zygmund–Orlicz
Exponent Equivalence (`q > 2`):** -/
theorem orlicz_to_lorentz_rearrangement_embedding {q M₀ : ℝ} (hq : 2 < q) (hM₀ : 0 < M₀) :
    (∀ {f_star ψ : ℝ → ℝ}, Measurable f_star → (∀ t ∈ Ioc (0 : ℝ) M₀, 0 ≤ f_star t) →
      Monotone ψ → (∀ s : ℝ, 0 ≤ s → 1 ≤ ψ s) →
      IntegrableOn (fun s : ℝ => (ψ s) ^ (-(q - 1))) (Ioi (0 : ℝ)) →
      IntegrableOn
        (fun t : ℝ => (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) (Ioc (0 : ℝ) M₀) →
      IntegrableOn (fun t : ℝ => f_star t * t ^ (-1 / q)) (Ioc (0 : ℝ) M₀) ∧
        (∫ t in Ioc (0 : ℝ) M₀, f_star t * t ^ (-1 / q)) ≤
          (q / (q - 2)) * M₀ ^ (1 - 1 / q) +
            (q * ∫ s in Ioi (0 : ℝ), (ψ s) ^ (-(q - 1))) ^ (1 / q) *
              (∫ t in Ioc (0 : ℝ) M₀,
                (f_star t) ^ (q / (q - 1)) * ψ (Real.posLog (f_star t))) ^ (1 - 1 / q)) ∧
    (∀ {β : ℝ}, IntegrableOn (fun s : ℝ => ((1 + s) ^ β) ^ (-(q - 1))) (Ioi (0 : ℝ)) ↔
      1 / (q - 1) < β) :=
  ⟨fun hf_m hf_nn hψ_m hψ_1 hψ_i horl_i =>
      HartogsSzegoParity.orlicz_to_lorentz_integral_bound hq hM₀ hf_m hf_nn hψ_m hψ_1 hψ_i horl_i,
    fun {_} => HartogsSzegoParity.zygmund_orlicz_integrable_iff (by linarith)⟩

end HartogsSzegoParityStatements
