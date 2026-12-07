import PolydiscSharp.Main

/-!
# Sharp `L^p` and Zygmund–Orlicz Bounds for the Szegő Projection on the Polydisc Boundary

This file collects the twelve self-contained headline theorems of the `polydisc-sharp-szego-bounds`
formalization. Every theorem statement in `namespace PolydiscSharpStatements` is expressed purely
in terms of `Mathlib` definitions (`MeasureTheory.Lp`, `eLpNorm`, `Submodule.topologicalClosure`,
`Real.posLog`, `Measure.pi`, `deriv`, `ContinuousLinearMap`), with zero project-defined constants
appearing in any statement type (mechanically verified by `#statement_constants` in `Audit.lean`).

## Scope Summary

1. **Unconditional Bidisc (`n = 2`) Sharpness (`Theorems 1–4`):**
   - Total boundary mass `σ(∂𝔻²) = 4π²` and uniqueness of the bounded `L^p(∂𝔻²)` extension of the
     full-boundary Szegő projection (`bidisc_szego_extension_unique`);
   - Unconditional two-sided sharp `L^p(∂𝔻²)` operator-norm bounds across all `1 < p < ∞`:
     `1 / (18432 e³ (p - 1)²) ≤ ‖T_p‖ ≤ 65536 / (p - 1)²` for `1 < p ≤ 2`,
     `(1 / (73728 e³)) p² ≤ (1 / (18432 e³)) (p - 1)² ≤ ‖T_p‖ ≤ 16384 p²` for `2 ≤ p < ∞`, and
     `‖T_p‖ ≤ 16384 max(p, p/(p - 1))²` globally (`bidisc_szego_sharp_Lp_bounds`);
   - Unconditional Zygmund–Orlicz `L(log⁺ L)²(∂𝔻²) → L¹(∂𝔻²)` modular, Luxemburg, and extension
     bounds (`bidisc_szego_orlicz_endpoint`);
   - Unconditional strong-`L¹` sharpness on `L(log⁺ L)^β(∂𝔻²)` for all `0 ≤ β < 2` (in both
     modular and Luxemburg forms) and failure of weak-type `(1, 1)` (`bidisc_szego_endpoint_sharpness`).

2. **Unconditional All-Dimension `n`-Polydisc (`n ≥ 2`) Kernel & Lower Bounds (`Theorems 5–9`):**
   - Exact Schwinger integral and integration-by-parts identities for the topological-boundary `n`-polydisc Szegő
     kernel `S_n(x)` (`polydisc_schwinger_kernel_identities`) and the `n`-dimensional cone lower
     bound `‖S_n(x)‖ ≥ γ_n / (θ ∏_{k ≠ 0} s_k²)` (`polydisc_schwinger_cone_lower_bound`);
   - Total surface mass `σ_n(∂𝔻ⁿ) = 2 n πⁿ`, positive corner representing density `f_w` with unit
     `L¹` mass, `L^∞` bound `2^{n-1} (1 - r)^{-(2n-1)}`, exact monomial reproduction, and cone `L¹`
     integral lower bound `‖P_s f_w‖_{L¹(∂𝔻ⁿ)} ≥ (γ_n / (2n)) (log(1/(1 - r)))^n`
     (`polydisc_corner_density_and_cone_L1`);
   - Unconditional matching `L^p(∂𝔻ⁿ)` operator-norm lower bounds across all `n ≥ 2`:
     `c_n / (p - 1)^n ≤ ‖T_p‖` (`1 < p ≤ 2`) and `c_n (p - 1)^n ≤ ‖T_p‖` (`2 ≤ p < ∞`)
     (`polydisc_szego_Lp_lower_bounds_all_dim`);
   - Unconditional strong-`L¹` failure for all `ψ(t) = o((log⁺ t)^n)` and `0 ≤ β < n` (modular &
     Luxemburg), quantitative weak-`L¹` box-simplex lower bound `≳_n L^{n-1}`, and weak-`L¹`
     failure on `L(log⁺ L)^β(∂𝔻ⁿ) → L^{1,∞}(∂𝔻ⁿ)` for all `0 ≤ β < n - 1` including weak-`(1, 1)`
     failure at `β = 0` (`polydisc_strong_and_weak_L1_sharpness`).

3. **Yano Extrapolation, Modulation, `(M_1)`, and `n ≥ 3` Upper Bounds (`Theorems 10–12`):**
   - Unconditional Yano power inequality `u^{(m+1)/(m+2)} ≤ 2u + 2^{-m/2}` and explicit
     finite-measure Yano extrapolation theorem (`yano_extrapolation_modular_and_luxemburg`);
   - Unconditional zero-remainder discrete-to-homogeneous modulation identity, `L^p` unitary
     conjugation, and verification of M. Wojciechowski's `(M_1)` dyadic `r`-frame condition for
     the even extension `M(ξ) = (|ξ₀| + |ξ₁|) / ∑_j |ξ_j|`
     (`polydisc_modulation_and_wojciechowski_M1`);
   - Deduction of the sharp `n ≥ 3` two-sided `(p - 1)^{-n}` / `p^n` operator-norm bounds and
     `L(log⁺ L)^n(∂𝔻ⁿ) → L¹(∂𝔻ⁿ)` endpoint (`polydisc_sharp_upper_and_orlicz_from_multiplier`) from
     the explicit pure-Mathlib4 `p`-uniform periodic multiplier hypothesis `hWoj` (resting on
     M. Wojciechowski, *Studia Math.* **140** (2000), Theorem 1(i), p. 276) together with the
     unconditionally formalized `4(p + p')` 1D disc Bergman bound, auxiliary face decomposition,
     self-adjoint duality, and Yano extrapolation.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal Interval BigOperators

namespace PolydiscSharpStatements

private theorem hardy_eq_pure (n : ℕ) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    (Submodule.span ℂ
      {f : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
        (f : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure =
      SzegoSection.hardy n := by
  intro arc area σ
  have hσ : σ = PolydiscMoments.surface n := rfl
  change (Submodule.span ℂ
      {f : Lp ℂ 2 (PolydiscMoments.surface n) | ∃ j : Fin n → ℕ,
        (f : (Fin n → ℂ) → ℂ) =ᵐ[PolydiscMoments.surface n] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure =
    SzegoSection.hardy n
  unfold SzegoSection.hardy
  congr 2
  ext f
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    apply Lp.ext
    refine (HardyDensity.mode_ae j).trans ?_
    filter_upwards [hj] with z hz
    simpa [ProductCauchy.multi] using hz.symm
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    refine (HardyDensity.mode_ae j).trans ?_
    exact Eventually.of_forall (fun z => by simp [ProductCauchy.multi])

private theorem proj_spec_pure (n : ℕ) (f : HardyDensity.L2 n) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    (SzegoSection.hardy n).starProjection f ∈ H2 ∧
      ∀ h ∈ H2, ⟪h, f - (SzegoSection.hardy n).starProjection f⟫_ℂ = 0 := by
  intro arc area σ H2
  have hH2 : H2 = SzegoSection.hardy n := hardy_eq_pure n
  rw [hH2]
  refine ⟨Submodule.starProjection_apply_mem _ _, fun h hh => ?_⟩
  exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f h hh)

private theorem proj_unique_pure (n : ℕ) {f g : HardyDensity.L2 n} :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) → (SzegoSection.hardy n).starProjection f = g := by
  intro arc area σ H2 hg ho
  have hH2 : H2 = SzegoSection.hardy n := hardy_eq_pure n
  rw [hH2] at hg ho
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg
    (fun w hw => inner_eq_zero_symm.mp (ho w hw))

/-! ## Group I. Unconditional Bidisc (`n = 2`) Sharpness -/

/-- **Theorem 1 (`Bidisc Boundary Mass and Unique L^p Extension`).**
The 3-dimensional topological boundary measure `σ` on `∂𝔻² = (∂𝔻 × 𝔻) ∪ (𝔻 × ∂𝔻)` has total mass
`4π²`, and for every `1 < p < ∞` there is at most one continuous linear operator on `L^p(σ)` that
agrees on `L^p(σ) ∩ L²(σ)` with the orthogonal projection onto `H²(∂𝔻²)`. -/
theorem bidisc_szego_extension_unique :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin 2 → ℂ) :=
      ∑ h : Fin 2, Measure.pi (fun i : Fin 2 => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin 2 → ℕ,
          (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin 2, z i ^ j i}).topologicalClosure
    σ univ = ENNReal.ofReal (4 * Real.pi ^ 2) ∧
      ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p →
        ∀ (T T' : Lp ℂ (ENNReal.ofReal p) σ →L[ℂ] Lp ℂ (ENNReal.ofReal p) σ),
          (∀ (x : Lp ℂ (ENNReal.ofReal p) σ) (f g : Lp ℂ 2 σ),
            (x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] f →
            g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) →
            (T x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] g) →
          (∀ (x : Lp ℂ (ENNReal.ofReal p) σ) (f g : Lp ℂ 2 σ),
            (x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] f →
            g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) →
            (T' x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] g) →
          T = T' := by
  intro arc area σ H2
  refine ⟨BidiscSharp.surface_univ, fun p _ hp T T' hT hT' => ?_⟩
  have e : T = CauchyLp.boundedSzego p hp := CauchyLp.unique_extension p hp T
    (fun x y xy => hT x y _ xy (proj_spec_pure 2 y).1 (proj_spec_pure 2 y).2)
  have e' : T' = CauchyLp.boundedSzego p hp := CauchyLp.unique_extension p hp T'
    (fun x y xy => hT' x y _ xy (proj_spec_pure 2 y).1 (proj_spec_pure 2 y).2)
  rw [e, e']

/-- **Theorem 2 (`Unconditional Two-Sided Sharp L^p Bounds on ∂𝔻² Across All 1 < p < ∞`).**
For every `1 < p < ∞`, the orthogonal Szegő projection onto `H²(∂𝔻²)` admits an idempotent
continuous linear extension `T` on `L^p(∂𝔻²)` satisfying:
- Global upper bound `‖T‖ ≤ 16384 max(p, p/(p - 1))²`;
- Near `p = 1` (`1 < p ≤ 2`): `1 / (18432 e³ (p - 1)²) ≤ ‖T‖ ≤ 65536 / (p - 1)²`;
- Large `p` (`2 ≤ p < ∞`): `(1 / (18432 e³)) (p - 1)² ≤ ‖T‖`, `(1 / (73728 e³)) p² ≤ ‖T‖`,
  and `‖T‖ ≤ 16384 p²`. -/
theorem bidisc_szego_sharp_Lp_bounds (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin 2 → ℂ) :=
      ∑ h : Fin 2, Measure.pi (fun i : Fin 2 => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin 2 → ℕ,
          (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin 2, z i ^ j i}).topologicalClosure
    ∃ T : Lp ℂ (ENNReal.ofReal p) σ →L[ℂ] Lp ℂ (ENNReal.ofReal p) σ,
      (∀ (x : Lp ℂ (ENNReal.ofReal p) σ) (f g : Lp ℂ 2 σ),
        (x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] f →
        g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) →
        (T x : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] g) ∧
      ‖T‖ ≤ 16384 * (max p (p / (p - 1))) ^ 2 ∧
      (p ≤ 2 → 1 / (18432 * Real.exp 3 * (p - 1) ^ 2) ≤ ‖T‖ ∧ ‖T‖ ≤ 65536 / (p - 1) ^ 2) ∧
      (2 ≤ p → (1 / (18432 * Real.exp 3)) * (p - 1) ^ 2 ≤ ‖T‖ ∧
        (1 / (73728 * Real.exp 3)) * p ^ 2 ≤ ‖T‖ ∧ ‖T‖ ≤ 16384 * p ^ 2) := by
  intro arc area σ H2
  have hmain := PolydiscSharp.bidisc_szego_norm_all_exponents p hp
  refine ⟨CauchyLp.boundedSzego p hp, fun x f g xf hg ho => ?_, hmain.1, hmain.2.1, hmain.2.2⟩
  rw [← proj_unique_pure 2 hg ho]
  exact CauchyLp.agrees_with_orthogonal p hp x f xf

/-- **Theorem 3 (`Unconditional Bidisc Zygmund–Orlicz L(log⁺ L)² → L¹ Endpoint`).**
On `∂𝔻²`, the Szegő projection satisfies explicit modular and Luxemburg norm bounds from
`L(log⁺ L)²(∂𝔻²)` into `L¹(∂𝔻²)` and extends to all measurable functions with finite
`L(log⁺ L)²(∂𝔻²)` modular (cf. Knopf 1989, Corollary 3.4). -/
theorem bidisc_szego_orlicz_endpoint :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin 2 → ℂ) :=
      ∑ h : Fin 2, Measure.pi (fun i : Fin 2 => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin 2 → ℕ,
          (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin 2, z i ^ j i}).topologicalClosure
    ∃ K0 K1 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧
      (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
        g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
        Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ 2) σ →
        (∫ z, ‖g z‖ ∂σ) ≤ K0 + K1 * ∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ 2 ∂σ) ∧
      (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
        g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
        Integrable (fun z => ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ 2) σ →
        (∫ z, ‖g z‖ ∂σ) ≤ (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ 2 ∂σ) ≤ 1}) ∧
      (∀ (f : (Fin 2 → ℂ) → ℂ) (hf : Measurable f),
        Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ 2) σ →
        ∃ u : Lp ℂ 1 σ,
          ‖u‖ ≤ K0 + K1 * (∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ 2 ∂σ) ∧
          (∀ (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
            g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
            (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] g)) := by
  intro arc area σ H2
  have hb := PolydiscSharp.bidisc_orlicz_endpoint_bounds
  dsimp only at hb
  let K0 := PolydiscSharp.yanoConst0 (4 * Real.pi ^ 2) 65536 2
  let K1 := PolydiscSharp.yanoConst1 (4 * Real.pi ^ 2) 65536 2
  have hK0 : 0 ≤ K0 := by
    dsimp [K0, PolydiscSharp.yanoConst0]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact tsum_nonneg (fun j => by positivity)
  have hK1 : 0 ≤ K1 := by dsimp [K1, PolydiscSharp.yanoConst1]; positivity
  refine ⟨K0, K1, hK0, hK1, ?_, ?_, ?_⟩
  · intro f hf hf2 g hg ho hmod
    rw [← proj_unique_pure 2 hg ho]
    exact hb.1 f hf hf2 hmod
  · intro f hf hf2 g hg ho hphi
    rw [← proj_unique_pure 2 hg ho]
    exact hb.2.1 f hf hf2 hphi
  · intro f hf hmod
    obtain ⟨u, hu_norm, hu_ae⟩ := hb.2.2 f hf hmod
    refine ⟨u, hu_norm, fun hf2 g hg ho => ?_⟩
    rw [← proj_unique_pure 2 hg ho]
    exact hu_ae hf2

/-- **Theorem 4 (`Unconditional Bidisc Strong-L¹ Optimality and Weak-(1,1) Failure`).**
On `∂𝔻²`, the Zygmund–Orlicz exponent `2` is sharp (`unbounded on L(log⁺ L)^β → L¹ for every
0 ≤ β < 2` in both modular and Luxemburg forms), and the Szegő projection is not of weak type
`(1, 1)` (cf. Knopf 1989, Theorem 4.1, pp. 68–70). -/
theorem bidisc_szego_endpoint_sharpness :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin 2 → ℂ) :=
      ∑ h : Fin 2, Measure.pi (fun i : Fin 2 => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin 2 → ℕ,
          (u : (Fin 2 → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin 2, z i ^ j i}).topologicalClosure
    (∀ (β : ℝ), 0 ≤ β → β < 2 → ∀ (C : ℝ), 0 ≤ C →
      (∃ f g : Lp ℂ 2 σ, (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal C * (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β) ∂σ) <
          ∫⁻ z, ‖g z‖ₑ ∂σ) ∧
      (∃ f g : Lp ℂ 2 σ, (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal (C * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β ∂σ) ≤ 1}) <
          ∫⁻ z, ‖g z‖ₑ ∂σ)) ∧
    (∀ (C : ℝ), 0 ≤ C →
      ∃ (f g : Lp ℂ 2 σ) (lam : ℝ),
        (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧ 0 < lam ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal C * (∫⁻ z, ‖f z‖ₑ ∂σ) <
          ENNReal.ofReal lam * σ {z : Fin 2 → ℂ | lam < ‖g z‖}) := by
  intro arc area σ H2
  refine ⟨fun β hβ0 hβ2 C hC => ?_, fun C hC => ?_⟩
  · obtain ⟨⟨f1, g1, rfl, hB1, hm1⟩, ⟨f2, g2, rfl, hB2, hm2⟩⟩ :=
      PolydiscSharp.polydisc_log_exponent_sharp (by decide : 2 ≤ 2) hβ0 (by simpa using hβ2) C hC
    exact ⟨⟨f1, _, proj_spec_pure 2 f1, hB1, hm1⟩, ⟨f2, _, proj_spec_pure 2 f2, hB2, hm2⟩⟩
  · obtain ⟨f, g, lam, rfl, hlam, hB, _, hwk⟩ :=
      PolydiscSharp.polydisc_weak_L1_log_sharp (by decide : 2 ≤ 2) (β := 0) le_rfl (by norm_num) C hC
    exact ⟨f, _, lam, proj_spec_pure 2 f, hlam, hB, hwk⟩

/-! ## Group II. All-Dimension `n`-Polydisc (`n ≥ 2`) Kernel & Unconditional Lower Bounds -/

/-- **Theorem 5 (`Schwinger Integral and Integration-by-Parts Identities for S_n`).**
For every `n ≥ 2` and `x ∈ 𝔻^n`, the topological-boundary `n`-polydisc Szegő kernel `S_n(x)` satisfies the
Schwinger integral formula `2 π^n S_n(x) = ∫_0^1 t^{n-1} / (∏_i (1 - t x_i)^2) dt`, and when
`x_0 ≠ 0` integrates by parts into the leading corner pole minus a controllable remainder integral
(`Theorem 1.2(a)`, eqs. `(1.7)–(1.8)`). -/
theorem polydisc_schwinger_kernel_identities (n : ℕ) (hn : 2 ≤ n)
    (x : Fin n → ℂ) (hx : ∀ i : Fin n, ‖x i‖ < 1) :
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩
    let rest : Finset (Fin n) := Finset.univ.erase i₀
    let S_n : ℂ := (1 / (2 * (Real.pi : ℂ) ^ n)) *
      ∑' j : Fin n → ℕ,
        (((∏ i : Fin n, ((j i : ℝ) + 1)) / (∑ i : Fin n, ((j i : ℝ) + 1)) : ℝ) : ℂ) *
          ∏ i : Fin n, x i ^ j i
    let g_deriv : ℝ → ℂ := fun t =>
      ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 2) * (∏ k ∈ rest, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) +
        (t : ℂ) ^ (n - 1) *
          ∑ m ∈ rest,
            (∏ k ∈ rest.erase m, ((1 - (t : ℂ) * x k) ^ 2)⁻¹) *
              (2 * x m * ((1 - (t : ℂ) * x m) ^ 3)⁻¹)
    2 * (Real.pi : ℂ) ^ n * S_n =
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (n - 1) / ∏ i : Fin n, (1 - (t : ℂ) * x i) ^ 2) ∧
    (x i₀ ≠ 0 →
      2 * (Real.pi : ℂ) ^ n * S_n =
        1 / (x i₀ * (1 - x i₀) * ∏ k ∈ rest, (1 - x k) ^ 2) -
          (1 / x i₀) * ∫ t in (0 : ℝ)..1, g_deriv t / (1 - (t : ℂ) * x i₀)) := by
  intro i₀ rest S_n g_deriv
  refine ⟨PolydiscSharp.schwinger_integral_eq (by omega) hx, fun hx0 => ?_⟩
  exact PolydiscSharp.schwinger_ibp_eq hn hx hx0

/-- **Theorem 6 (`All-Dimension Schwinger Cone Lower Bound for S_n`, Theorem 1.2(b)).**
For every `n ≥ 2`, on the `n`-dimensional corner cone where `3/4 ≤ r < 1`, `1 - r ≤ θ ≤ θ_n`,
`M_n θ ≤ s_k ≤ 1/2`, and `|v_k| ≤ s_k` (`k ≠ 0`), the topological-boundary `n`-polydisc Szegő kernel satisfies
`‖x_k‖ < 1` for all `k` and `‖S_n(x)‖ ≥ γ_n / (θ ∏_{k ≠ 0} s_k²)` with explicit closed-form
constants `M_n = (1536 (n - 1) 64^{n - 1})²`, `θ_n = 1 / (4 M_n)`, and
`γ_n = 1 / (2^{n + 3} 9^{n - 1} π^n)`. -/
theorem polydisc_schwinger_cone_lower_bound (n : ℕ) (hn : 2 ≤ n) (r θ : ℝ)
    (s v : Fin n → ℝ) (hr : 3 / 4 ≤ r) (hr1 : r < 1) :
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩
    let rest : Finset (Fin n) := Finset.univ.erase i₀
    let M_n : ℝ := (1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1)) ^ 2
    let θ_n : ℝ := 1 / (4 * M_n)
    let γ_n : ℝ := 1 / (2 ^ (n + 3) * 9 ^ (n - 1) * Real.pi ^ n)
    let x : Fin n → ℂ := fun k =>
      if k = i₀ then (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
      else (r : ℂ) * (((1 - s k : ℝ) : ℂ) - (v k : ℂ) * Complex.I)
    let S_n : ℂ := (1 / (2 * (Real.pi : ℂ) ^ n)) *
      ∑' j : Fin n → ℕ,
        (((∏ i : Fin n, ((j i : ℝ) + 1)) / (∑ i : Fin n, ((j i : ℝ) + 1)) : ℝ) : ℂ) *
          ∏ i : Fin n, x i ^ j i
    1 - r ≤ θ → θ ≤ θ_n →
      (∀ k ∈ rest, M_n * θ ≤ s k) →
      (∀ k ∈ rest, s k ≤ 1 / 2) →
      (∀ k ∈ rest, |v k| ≤ s k) →
      (∀ k : Fin n, ‖x k‖ < 1) ∧ γ_n / (θ * ∏ k ∈ rest, (s k) ^ 2) ≤ ‖S_n‖ := by
  intro i₀ rest M_n θ_n γ_n x S_n hδθ hθ hs_lo hs_hi hv
  exact PolydiscSharp.schwinger_cone_lower_bound hn hr hr1 hδθ hθ hs_lo hs_hi hv

/-- **Theorem 7 (`Positive Corner Representing Density and Cone L¹ Lower Bound on ∂𝔻ⁿ`).**
For every `n ≥ 2`, the `(2n - 1)`-dimensional boundary measure `σ_n` on `∂𝔻ⁿ` has total mass
`2 n πⁿ`, and for every `0 ≤ r < 1` there is a non-negative bounded density `f_w` on `∂𝔻ⁿ` with
unit `L¹` mass, `L^∞` bound `2^{n - 1} / (1 - r)^{2n - 1}`, exact reproduction of every holomorphic
monomial at `w = (r, ..., r)`, and cone `L¹(∂𝔻ⁿ)` projection norm bounded below by
`(γ_n / (2 n)) (log(1 / (1 - r)))^n` whenever `3/4 ≤ r < 1` and `1 - r ≤ θ_n²`
(`Theorem 1.3(a)`, eq. `(1.11)`). -/
theorem polydisc_corner_density_and_cone_L1 (n : ℕ) (hn : 2 ≤ n) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    let M_n : ℝ := (1536 * ((n - 1 : ℕ) : ℝ) * 64 ^ (n - 1)) ^ 2
    let θ_n : ℝ := 1 / (4 * M_n)
    let γ_n : ℝ := 1 / (2 ^ (n + 3) * 9 ^ (n - 1) * Real.pi ^ n)
    σ univ = ENNReal.ofReal (2 * (n : ℝ) * Real.pi ^ n) ∧
      ∀ (r : ℝ), 0 ≤ r → r < 1 →
        ∃ (f : (Fin n → ℂ) → ℝ) (hf2 : MemLp (fun z => (f z : ℂ)) 2 σ) (g : Lp ℂ 2 σ),
          Measurable f ∧
          (∀ z, 0 ≤ f z ∧ f z ≤ 2 ^ (n - 1) / (1 - r) ^ (2 * n - 1)) ∧
          (∫ z, f z ∂σ) = 1 ∧
          (∀ j : Fin n → ℕ,
            (∫ z, (∏ i : Fin n, z i ^ j i) * (f z : ℂ) ∂σ) = (r : ℂ) ^ (∑ i : Fin n, j i)) ∧
          (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, hf2.toLp (fun z => (f z : ℂ)) - g⟫_ℂ = 0) ∧
          (3 / 4 ≤ r → 1 - r ≤ θ_n ^ 2 →
            ENNReal.ofReal ((γ_n / (2 * (n : ℝ))) * (Real.log (1 / (1 - r))) ^ n) ≤
              ∫⁻ z, ‖g z‖ₑ ∂σ) := by
  intro arc area σ H2 M_n θ_n γ_n
  refine ⟨PolydiscSharp.surface_univ_eq n, fun r hr hr1 => ?_⟩
  let f := PolydiscSharp.cornerDensityReal hn r
  have hf_meas : Measurable f := PolydiscSharp.measurable_cornerDensityReal hn r
  have hf2 : MemLp (fun z => (f z : ℂ)) 2 σ := PolydiscSharp.cornerDensity_memLp hn hr hr1 2
  let g : Lp ℂ 2 σ := (SzegoSection.hardy n).starProjection (hf2.toLp (fun z => (f z : ℂ)))
  refine ⟨f, hf2, g, hf_meas, ?_, ?_, ?_, proj_spec_pure n _, ?_⟩
  · intro z
    obtain ⟨hnn, hub⟩ := PolydiscSharp.cornerDensity_bounds hn hr hr1 z
    rw [PolydiscSharp.cornerDensity, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hub
    exact ⟨hnn, hub⟩
  · have hu := (PolydiscSharp.cornerDensity_integral_norm_eq_one hn hr hr1).1
    refine (integral_congr_ae (Eventually.of_forall (fun z => ?_))).trans hu
    have hnn := (PolydiscSharp.cornerDensity_bounds hn hr hr1 z).1
    simp [f, PolydiscSharp.cornerDensity, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  · intro j
    have hm := PolydiscSharp.cornerDensity_monomial_moment hn hr hr1 j
    refine (integral_congr_ae (Eventually.of_forall (fun z => ?_))).trans hm
    simp [f, PolydiscMoments.monomial, PolydiscSharp.cornerDensity]
  · intro hr34 hsmall
    exact PolydiscSharp.cornerProjection_L1_lower hn hr34 hr1 hsmall

/-- **Theorem 8 (`Unconditional All-Dimension L^p(∂𝔻ⁿ) Lower Bounds Across All 1 < p < ∞`).**
For every dimension `n ≥ 2`, there is an explicit constant `c_n > 0` such that for every `1 < p < ∞`
and every continuous linear operator `T` on `L^p(∂𝔻ⁿ)` agreeing on `L^p ∩ L²` with the orthogonal
Szegő projection onto `H²(∂𝔻ⁿ)`:
- `c_n / (p - 1)^n ≤ ‖T‖` whenever `1 < p ≤ 2`;
- `c_n * (p - 1)^n ≤ ‖T‖` whenever `2 ≤ p < ∞`. -/
theorem polydisc_szego_Lp_lower_bounds_all_dim (n : ℕ) (hn : 2 ≤ n) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p →
        ∀ (T : Lp ℂ (ENNReal.ofReal p) σ →L[ℂ] Lp ℂ (ENNReal.ofReal p) σ),
          (∀ (x : Lp ℂ (ENNReal.ofReal p) σ) (f g : Lp ℂ 2 σ),
            (x : (Fin n → ℂ) → ℂ) =ᵐ[σ] f →
            g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) →
            (T x : (Fin n → ℂ) → ℂ) =ᵐ[σ] g) →
          (p ≤ 2 → c_n / (p - 1) ^ n ≤ ‖T‖) ∧
          (2 ≤ p → c_n * (p - 1) ^ n ≤ ‖T‖) := by
  intro arc area σ H2
  refine ⟨PolydiscSharp.polydiscLowerConst n, PolydiscSharp.polydiscLowerConst_pos hn,
    fun p _ hp T hT => ⟨fun hp2 => ?_, fun hp2 => ?_⟩⟩
  · exact PolydiscSharp.polydisc_extension_norm_lower hn p hp hp2 T
      (fun x f hxf => hT x f _ hxf (proj_spec_pure n f).1 (proj_spec_pure n f).2)
  · exact PolydiscSharp.polydisc_extension_norm_lower_ge_two hn p hp2 T
      (fun x f hxf => hT x f _ hxf (proj_spec_pure n f).1 (proj_spec_pure n f).2)

/-- **Theorem 9 (`Unconditional All-Dimension Strong-L¹ and Weak-L¹ Endpoint Sharpness`).**
For every dimension `n ≥ 2`:
1. **Strong-`L¹` failure below `(log⁺ L)^n`:** For every non-decreasing `ψ : ℝ → ℝ` with `ψ ≥ 0` on
   `[0, ∞)` and `ψ(t) / (log⁺ t)^n → 0`, and in particular for every `0 ≤ β < n` (in both modular
   and Luxemburg norm forms), `P_s` is unbounded into `L¹(∂𝔻ⁿ)`;
2. **Quantitative weak-`L¹` box-simplex lower bound & failure below `(log⁺ L)^{n - 1}`:** There are
   explicit `L_0 > 0` and `c'_n > 0` such that for all `L ≥ L_0` there is a unit-`L¹` bounded
   density `f` with `λ σ_n({‖P_s f‖ > λ}) ≥ c'_n L^{n - 1}`; consequently, for all `0 ≤ β < n - 1`,
   `P_s` is unbounded from `L(log⁺ L)^β(∂𝔻ⁿ)` into `L^{1, ∞}(∂𝔻ⁿ)` (recovering weak-type `(1, 1)`
   failure at `β = 0`; cf. Knopf 1989, Theorem 4.1, and Knopf 1991, Section 3, Remark (c)). -/
theorem polydisc_strong_and_weak_L1_sharpness (n : ℕ) (hn : 2 ≤ n) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    -- (1a) General `ψ = o((log⁺ t)^n)` strong-L^1 unboundedness
    (∀ (ψ : ℝ → ℝ), (∀ t ≥ 0, 0 ≤ ψ t) → MonotoneOn ψ (Ici 0) →
      Tendsto (fun t : ℝ => ψ t / (Real.posLog t) ^ n) atTop (𝓝 0) →
      ∀ (C : ℝ), 0 ≤ C →
        ∃ f g : Lp ℂ 2 σ, (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧
          (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
          ENNReal.ofReal C * (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * ψ ‖f z‖) ∂σ) <
            ∫⁻ z, ‖g z‖ₑ ∂σ) ∧
    -- (1b) `L(log⁺ L)^β` (`0 ≤ β < n`) modular and Luxemburg unboundedness
    (∀ (β : ℝ), 0 ≤ β → β < (n : ℝ) → ∀ (C : ℝ), 0 ≤ C →
      (∃ f g : Lp ℂ 2 σ, (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal C * (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β) ∂σ) <
          ∫⁻ z, ‖g z‖ₑ ∂σ) ∧
      (∃ f g : Lp ℂ 2 σ, (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal (C * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ β ∂σ) ≤ 1}) <
          ∫⁻ z, ‖g z‖ₑ ∂σ)) ∧
    -- (2a) Quantitative weak-L^1 box-simplex `L^{n-1}` lower bound (`eq. (1.13)`)
    (∃ L0 c_wk : ℝ, 0 < L0 ∧ 0 < c_wk ∧
      ∀ L : ℝ, L0 ≤ L →
        ∃ (f g : Lp ℂ 2 σ) (lam : ℝ),
          (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧ 0 < lam ∧
          (∫⁻ z, ‖f z‖ₑ ∂σ) = 1 ∧
          (∀ᵐ z ∂σ, ‖f z‖ ≤ 2 ^ (n - 1) * Real.exp ((2 * (n : ℝ) - 1) * L)) ∧
          ENNReal.ofReal (c_wk * L ^ (n - 1)) ≤
            ENNReal.ofReal lam * σ {z : Fin n → ℂ | lam < ‖g z‖}) ∧
    -- (2b) Weak-L^1 failure on `L(log⁺ L)^β` (`0 ≤ β < n - 1`) & weak-(1,1) failure (`β = 0`)
    (∀ (β : ℝ), 0 ≤ β → β < (n : ℝ) - 1 → ∀ (C : ℝ), 0 ≤ C →
      ∃ (f g : Lp ℂ 2 σ) (lam : ℝ),
        (g ∈ H2 ∧ ∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) ∧ 0 < lam ∧
        (∃ B : ℝ, ∀ᵐ z ∂σ, ‖f z‖ ≤ B) ∧
        ENNReal.ofReal C * (1 + ∫⁻ z, ENNReal.ofReal (‖f z‖ * (Real.posLog ‖f z‖) ^ β) ∂σ) <
          ENNReal.ofReal lam * σ {z : Fin n → ℂ | lam < ‖g z‖} ∧
        ENNReal.ofReal C * (∫⁻ z, ‖f z‖ₑ ∂σ) <
          ENNReal.ofReal lam * σ {z : Fin n → ℂ | lam < ‖g z‖}) := by
  intro arc area σ H2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ hnn hmono hsub C hC
    obtain ⟨f, g, rfl, hB, hlt⟩ := PolydiscSharp.polydisc_strong_L1_psi_sharp hn hnn hmono hsub C hC
    exact ⟨f, _, proj_spec_pure n f, hB, hlt⟩
  · intro β hβ0 hβn C hC
    obtain ⟨⟨f1, g1, rfl, hB1, hm1⟩, ⟨f2, g2, rfl, hB2, hm2⟩⟩ :=
      PolydiscSharp.polydisc_log_exponent_sharp hn hβ0 hβn C hC
    exact ⟨⟨f1, _, proj_spec_pure n f1, hB1, hm1⟩, ⟨f2, _, proj_spec_pure n f2, hB2, hm2⟩⟩
  · let L0 := PolydiscSharp.weakBoxThreshold n
    let c_wk := PolydiscSharp.coneGamma n / (2 * (16 * (n : ℝ)) ^ (n - 1))
    have hL0_pos : 0 < L0 := by
      dsimp [L0, PolydiscSharp.weakBoxThreshold]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact lt_of_lt_of_le (by linarith : 0 < 32 * (n : ℝ)) (le_max_left _ _)
    have hc_pos : 0 < c_wk := by
      dsimp [c_wk]; positivity [PolydiscSharp.coneGamma_pos n]
    refine ⟨L0, c_wk, hL0_pos, hc_pos, fun L hL => ?_⟩
    have hLpos : 0 < L := lt_of_lt_of_le hL0_pos hL
    let r : ℝ := 1 - Real.exp (-L)
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [Real.exp_le_one_iff.mpr (by linarith : -L ≤ 0)]
    have hr1 : r < 1 := by dsimp [r]; linarith [Real.exp_pos (-L)]
    let f : HardyDensity.L2 n := PolydiscSharp.cornerDatum hn hr0 hr1
    let g : HardyDensity.L2 n := (SzegoSection.hardy n).starProjection f
    let lam : ℝ := PolydiscSharp.coneGamma n * Real.exp (3 * L / 4)
    have hfae := PolydiscSharp.cornerDatum_ae hn hr0 hr1
    refine ⟨f, g, lam, proj_spec_pure n f, by dsimp [lam]; positivity [PolydiscSharp.coneGamma_pos n],
      ?_, ?_, PolydiscSharp.cornerProjection_weak_L1_lower hn hL⟩
    · refine (lintegral_congr_ae ?_).trans (PolydiscSharp.cornerDensity_integral_norm_eq_one hn hr0 hr1).2
      filter_upwards [hfae] with z hz
      exact congrArg eNorm hz
    · filter_upwards [hfae] with z hz
      have hzn : ‖(f : (Fin n → ℂ) → ℂ) z‖ = ‖PolydiscSharp.cornerDensity hn r z‖ := congrArg norm hz
      change ‖(f : (Fin n → ℂ) → ℂ) z‖ ≤ _
      rw [hzn]
      have hb := (PolydiscSharp.cornerDensity_bounds hn hr0 hr1 z).2
      have hδ : 1 - r = Real.exp (-L) := by dsimp [r]; ring
      rw [hδ, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg] at hb
      have hcast : -(((2 * n - 1 : ℕ) : ℝ) * -L) = (2 * (n : ℝ) - 1) * L := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; ring
      rwa [hcast] at hb
  · intro β hβ0 hβn C hC
    obtain ⟨f, g, lam, rfl, hlam, hB, h1, h2⟩ :=
      PolydiscSharp.polydisc_weak_L1_log_sharp hn hβ0 hβn C hC
    exact ⟨f, _, lam, proj_spec_pure n f, hlam, hB, h1, h2⟩

/-! ## Group III. Yano Extrapolation, Modulation, `(M_1)`, and `n ≥ 3` Sharp Upper Bounds -/

/-- **Theorem 10 (`Explicit Finite-Measure Yano Extrapolation Theorem`).**
1. Core Yano inequality: `u^{(m + 1) / (m + 2)} ≤ 2 u + 2^{-m / 2}` for all `u ≥ 0` and `m ≥ 1`;
2. On any finite measure space `(X, μ)`, any `L²(μ)` contraction `P` satisfying
   `‖P g‖_{L^p(μ)} ≤ C_0 / (p - 1)^n ‖g‖_{L^p(μ)}` across `1 < p ≤ 2` on bounded measurable functions
   satisfies explicit `L(log⁺ L)^n(μ) → L¹(μ)` modular and Luxemburg norm bounds and extends to all
   measurable functions with finite `L(log⁺ L)^n(μ)` modular (`Theorem 1.4(b)`, eq. `(1.14)`). -/
theorem yano_extrapolation_modular_and_luxemburg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hP_contr : ∀ y : Lp ℂ 2 μ, ‖P y‖ ≤ ‖y‖)
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hLp : ∀ (p : ℝ), 1 < p → p ≤ 2 → ∀ (g : X → ℂ) (hg_meas : Measurable g) (B : ℝ)
      (hB : ∀ x, ‖g x‖ ≤ B),
      eLpNorm (P ((MemLp.of_bound hg_meas.aestronglyMeasurable B
        (Eventually.of_forall hB)).toLp g)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C0 / (p - 1) ^ n) * eLpNorm g (ENNReal.ofReal p) μ) :
    let M0 : ℝ := μ.real univ
    let K0 : ℝ := Real.exp 1 * M0 +
      max 1 M0 * C0 * ∑' j : ℕ, (((j : ℝ) + 2) ^ n) * (2 : ℝ) ^ (-((j : ℝ) + 1) / 2)
    let K1 : ℝ := 2 ^ (n + 1) * Real.exp 2 * max 1 M0 * C0
    (∀ (u : ℝ) (m : ℕ), 0 ≤ u → 1 ≤ m →
      u ^ (((m : ℝ) + 1) / ((m : ℝ) + 2)) ≤ 2 * u + (2 : ℝ) ^ (-(m : ℝ) / 2)) ∧
    (∀ (f : X → ℂ), Measurable f → ∀ (hf2 : MemLp f 2 μ),
      Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ →
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤
        K0 + K1 * ∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) ∧
    (∀ (f : X → ℂ), Measurable f → ∀ (hf2 : MemLp f 2 μ),
      Integrable (fun x => ‖f x‖ * (1 + Real.posLog ‖f x‖) ^ n) μ →
      (∫ x, ‖(P (hf2.toLp f)) x‖ ∂μ) ≤
        (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ x, (‖f x‖ / lam) * (1 + Real.posLog (‖f x‖ / lam)) ^ n ∂μ) ≤ 1}) ∧
    (∀ (f : X → ℂ), Measurable f →
      Integrable (fun x => ‖f x‖ * (Real.posLog ‖f x‖) ^ n) μ →
      ∃ u : Lp ℂ 1 μ,
        ‖u‖ ≤ K0 + K1 * (∫ x, ‖f x‖ * (Real.posLog ‖f x‖) ^ n ∂μ) ∧
        (∀ hf2 : MemLp f 2 μ, (u : X → ℂ) =ᵐ[μ] P (hf2.toLp f))) := by
  intro M0 K0 K1
  have hy := PolydiscSharp.yano_extrapolation_finite_measure hn P hP_contr hC0 hLp
  exact ⟨fun u m hu hm => PolydiscSharp.yano_power_ineq hu hm, hy.1, hy.2.1, hy.2.2⟩

/-- **Theorem 11 (`Positive-Orthant Zero-Remainder Modulation and Wojciechowski (M_1) Bounds`).**
For every `n ≥ 2`:
1. Shifting `ℓ_j = k_j + 1 ≥ 1` transforms the discrete face multiplier
   `(k_0 + k_1 + 2) / ∑_j (k_j + 1)` into `(ℓ_0 + ℓ_1) / ∑_j ℓ_j` with identically zero remainder,
   and unitary modulation `e^{i ∑_j θ_j}` is an exact `L^p` isometry conjugating the two operators;
2. The coordinatewise even extension `M(ξ) = (|ξ_0| + |ξ_1|) / ∑_j |ξ_j|` satisfies `0 ≤ M(ξ) ≤ 1`,
   `(∏_{i ∈ α} |ξ_i|) |∂^α M(ξ)| ≤ (|α| + 1)!` away from `{ξ_j = 0}`, and the dyadic `r`-frame
   integral bound `(∏_j r_j^{m_j} / r_j) ∫_{Y_r} |∂^m M(ξ)| dξ ≤ 4^n ((∑_j m_j + 1)!)`, verifying
   Condition `(M_1)` of M. Wojciechowski (*Studia Math.* **140** (2000), p. 275). -/
theorem polydisc_modulation_and_wojciechowski_M1 (n : ℕ) (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩
    let i₁ : Fin n := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hn⟩
    let m_disc : (Fin n → ℕ) → ℝ := fun k =>
      ((k i₀ : ℝ) + (k i₁ : ℝ) + 2) / ∑ j : Fin n, ((k j : ℝ) + 1)
    let m_hom : (Fin n → ℝ) → ℝ := fun ξ =>
      (ξ i₀ + ξ i₁) / ∑ j : Fin n, ξ j
    let M_even : (Fin n → ℝ) → ℝ := fun ξ =>
      if ∀ j : Fin n, ξ j ≠ 0 then
        (|ξ i₀| + |ξ i₁|) / ∑ j : Fin n, |ξ j|
      else 0
    let iterDeriv : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ := fun α F =>
      List.foldr (fun i G x => deriv (fun t : ℝ => G (x + Pi.single i t)) 0) F α
    let multiList : (Fin n → ℕ) → List (Fin n) := fun m =>
      (List.finRange n).flatMap (fun j => List.replicate (m j) j)
    -- (1) Exact zero-remainder modulation identity & degree-0 homogeneity
    (∀ k : Fin n → ℕ,
      (∀ j : Fin n, 1 ≤ (k j : ℝ) + 1) ∧
      m_disc k = m_hom (fun j => (k j : ℝ) + 1) ∧
      (∀ (t : ℝ), 0 < t → ∀ ξ : Fin n → ℝ, m_hom (fun j => t * ξ j) = m_hom ξ)) ∧
    -- (2) Global [0, 1] range bound on M_even
    (∀ ξ : Fin n → ℝ, 0 ≤ M_even ξ ∧ M_even ξ ≤ 1) ∧
    -- (3) Pointwise iterated derivative bound away from `{ξ_j = 0}`
    (∀ (α : List (Fin n)) (ξ : Fin n → ℝ), (∀ j : Fin n, ξ j ≠ 0) →
      ((α.map (fun i => |ξ i|)).prod) * |iterDeriv α M_even ξ| ≤
        ((α.length + 1).factorial : ℝ)) ∧
    -- (4) Dyadic r-frame integral bound verifying Wojciechowski's Condition `(M_1)`
    (∀ (m : Fin n → ℕ) (r : Fin n → ℝ), (∀ j : Fin n, 0 < r j) →
      let Y_r : Set (Fin n → ℝ) := {ξ | ∀ j : Fin n, r j < |ξ j| ∧ |ξ j| ≤ 2 * r j}
      ((∏ j : Fin n, (r j) ^ m j / r j) *
        ∫ ξ in Y_r, |iterDeriv (multiList m) M_even ξ|) ≤
        4 ^ n * (((∑ j : Fin n, m j) + 1).factorial : ℝ)) := by
  intro i₀ i₁ m_disc m_hom M_even iterDeriv multiList
  have hiter_eq : ∀ (α : List (Fin n)) (F : (Fin n → ℝ) → ℝ),
      iterDeriv α F = PolydiscSharp.iteratedCoordDeriv α F := by
    intro α F
    induction α with
    | nil => rfl
    | cons i s ih =>
        change PolydiscSharp.coordDeriv i (iterDeriv s F) =
          PolydiscSharp.coordDeriv i (PolydiscSharp.iteratedCoordDeriv s F)
        rw [ih]
  have hM1 := PolydiscSharp.wojciechowski_M1_symbol_bounds hn
  refine ⟨fun k => PolydiscSharp.face_modulation_zero_remainder hn k, hM1.1, ?_, ?_⟩
  · intro α ξ hnz
    rw [hiter_eq]
    exact hM1.2.1 α ξ hnz
  · intro m r hr
    simp_rw [hiter_eq]
    exact hM1.2.2 m r hr

/-- **Theorem 12 (`Sharp n ≥ 3 Two-Sided L^p Bounds and L(log⁺ L)^n → L¹ Endpoint from Periodic Multiplier Bound`).**
Let `n ≥ 3` and `A ≥ 0`, and assume the `p`-uniform periodic multiplier bound `hWoj` (`eq. (1.18)`)
on `(0, 2π]^n` across `1 ≤ q ≤ 2` for the discrete face multiplier `(k_0 + k_1 + 2) / ∑_j (k_j + 1)`
(proved analytically in §4 of the accompanying paper via M. Wojciechowski, *Studia Math.* **140**
(2000), Theorem 1(i), p. 276, together with band-limited periodic transference down to `q = 1`).
Then with explicit constants `c_n > 0` and `C_n = n² A 4^{2n + 4}`:
1. For every `1 < p < ∞`, the orthogonal Szegő projection onto `H²(∂𝔻ⁿ)` extends to an idempotent
   continuous linear operator `T` on `L^p(∂𝔻ⁿ)` satisfying
   `c_n / (p - 1)^n ≤ ‖T‖ ≤ C_n / (p - 1)^n` (`1 < p ≤ 2`) and
   `c_n (p - 1)^n ≤ ‖T‖ ≤ C_n p^n` (`2 ≤ p < ∞`);
2. The Szegő projection satisfies explicit `L(log⁺ L)^n(∂𝔻ⁿ) → L¹(∂𝔻ⁿ)` modular and Luxemburg norm
   bounds and extends to all measurable functions with finite `L(log⁺ L)^n(∂𝔻ⁿ)` modular. -/
theorem polydisc_sharp_upper_and_orlicz_from_multiplier (n : ℕ) (hn3 : 3 ≤ n)
    (A : ℝ) (hA : 0 ≤ A) :
    let arc : Measure ℂ :=
      (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).map (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    let area : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
    let σ : Measure (Fin n → ℂ) :=
      ∑ h : Fin n, Measure.pi (fun i : Fin n => if i = h then arc else area)
    let H2 : Submodule ℂ (Lp ℂ 2 σ) :=
      (Submodule.span ℂ
        {u : Lp ℂ 2 σ | ∃ j : Fin n → ℕ,
          (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] fun z => ∏ i : Fin n, z i ^ j i}).topologicalClosure
    let torus : Measure (Fin n → ℝ) :=
      Measure.pi (fun _ : Fin n => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3⟩
    let i₁ : Fin n := ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn3⟩
    let m_disc : (Fin n → ℕ) → ℝ := fun k =>
      ((k i₀ : ℝ) + (k i₁ : ℝ) + 2) / ∑ j : Fin n, ((k j : ℝ) + 1)
    let C_n : ℝ := (n : ℝ) ^ 2 * A * 4 ^ (2 * n + 4)
    (∀ (s0 : Finset (Fin n → ℕ)) (c0 : (Fin n → ℕ) → ℂ) (q : ℝ),
      1 ≤ q → q ≤ 2 →
      eLpNorm (fun θ : Fin n → ℝ =>
          ∑ k ∈ s0, (m_disc k : ℂ) * c0 k *
            Complex.exp (Complex.I * ∑ l : Fin n, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) torus ≤
      ENNReal.ofReal A *
        eLpNorm (fun θ : Fin n → ℝ =>
          ∑ k ∈ s0, c0 k *
            Complex.exp (Complex.I * ∑ l : Fin n, (k l : ℂ) * (θ l : ℂ)))
        (ENNReal.ofReal q) torus) →
    ∃ (c_n K0 K1 : ℝ), 0 < c_n ∧ 0 ≤ K0 ∧ 0 ≤ K1 ∧
      (∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p →
        ∃ T : Lp ℂ (ENNReal.ofReal p) σ →L[ℂ] Lp ℂ (ENNReal.ofReal p) σ,
          (∀ x, T (T x) = T x) ∧
          (∀ (x : Lp ℂ (ENNReal.ofReal p) σ) (f g : Lp ℂ 2 σ),
            (x : (Fin n → ℂ) → ℂ) =ᵐ[σ] f →
            g ∈ H2 → (∀ h ∈ H2, ⟪h, f - g⟫_ℂ = 0) →
            (T x : (Fin n → ℂ) → ℂ) =ᵐ[σ] g) ∧
          (p ≤ 2 → c_n / (p - 1) ^ n ≤ ‖T‖ ∧ ‖T‖ ≤ C_n / (p - 1) ^ n) ∧
          (2 ≤ p → c_n * (p - 1) ^ n ≤ ‖T‖ ∧ ‖T‖ ≤ C_n * p ^ n)) ∧
      (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
        g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
        Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ n) σ →
        (∫ z, ‖g z‖ ∂σ) ≤ K0 + K1 * ∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ n ∂σ) ∧
      (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f) (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
        g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
        Integrable (fun z => ‖f z‖ * (1 + Real.posLog ‖f z‖) ^ n) σ →
        (∫ z, ‖g z‖ ∂σ) ≤ (K0 + K1) * sInf {lam : ℝ | 0 < lam ∧
          (∫ z, (‖f z‖ / lam) * (1 + Real.posLog (‖f z‖ / lam)) ^ n ∂σ) ≤ 1}) ∧
      (∀ (f : (Fin n → ℂ) → ℂ) (hf : Measurable f),
        Integrable (fun z => ‖f z‖ * (Real.posLog ‖f z‖) ^ n) σ →
        ∃ u : Lp ℂ 1 σ,
          ‖u‖ ≤ K0 + K1 * (∫ z, ‖f z‖ * (Real.posLog ‖f z‖) ^ n ∂σ) ∧
          (∀ (hf2 : MemLp f 2 σ) (g : Lp ℂ 2 σ),
            g ∈ H2 → (∀ h ∈ H2, ⟪h, hf2.toLp f - g⟫_ℂ = 0) →
            (u : (Fin n → ℂ) → ℂ) =ᵐ[σ] g)) := by
  intro arc area σ H2 torus i₀ i₁ m_disc C_n hWoj
  have hmain := PolydiscSharp.polydisc_sharp_bounds_from_wojciechowski hn3 hA hWoj
  dsimp only at hmain
  let c_n := PolydiscSharp.polydiscLowerConst n
  let K0 := PolydiscSharp.yanoConst0 (2 * (n : ℝ) * Real.pi ^ n) (PolydiscSharp.polydiscUpperConst n A) n
  let K1 := PolydiscSharp.yanoConst1 (2 * (n : ℝ) * Real.pi ^ n) (PolydiscSharp.polydiscUpperConst n A) n
  have hCn_nn : 0 ≤ PolydiscSharp.polydiscUpperConst n A := by
    unfold PolydiscSharp.polydiscUpperConst; positivity
  have hK0 : 0 ≤ K0 := by
    dsimp [K0, PolydiscSharp.yanoConst0]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact tsum_nonneg (fun j => by positivity)
  have hK1 : 0 ≤ K1 := by dsimp [K1, PolydiscSharp.yanoConst1]; positivity
  refine ⟨c_n, K0, K1, PolydiscSharp.polydiscLowerConst_pos (by omega), hK0, hK1, ?_, ?_, ?_, ?_⟩
  · intro p _ hp
    obtain ⟨T, hIdem, hAg, hle2, hge2⟩ := hmain.1 p hp
    refine ⟨T, hIdem, fun x f g hxf hg ho => ?_, hle2, hge2⟩
    rw [← proj_unique_pure n hg ho]
    exact hAg x f hxf
  · intro f hf hf2 g hg ho hmod
    rw [← proj_unique_pure n hg ho]
    exact hmain.2.1 f hf hf2 hmod
  · intro f hf hf2 g hg ho hphi
    rw [← proj_unique_pure n hg ho]
    exact hmain.2.2.1 f hf hf2 hphi
  · intro f hf hmod
    obtain ⟨u, hu_norm, hu_ae⟩ := hmain.2.2.2 f hf hmod
    refine ⟨u, hu_norm, fun hf2 g hg ho => ?_⟩
    rw [← proj_unique_pure n hg ho]
    exact hu_ae hf2

end PolydiscSharpStatements
