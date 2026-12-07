/-
Released under Apache 2.0 (see LICENSE-Apache-2.0.txt).

# Exact Spherical `L^p` Norm Dichotomy, Bernstein Subordination, and Antipodal-Hole Cap Witness

Formalizes the three spherical `L^p(S^{n-1}, σ)` results accompanying the weak-`(1, 1)` theory:

1. **Shifted Bernstein Subordination of the Ball-Poisson Operator (`§1`, `Theorem 2.1`):**
   * The shifted spectral function `bernsteinPhi n lam = √(lam + ((n - 2)/2)²) - (n - 2)/2`
     satisfies `bernsteinPhi n 0 = 0`, `bernsteinPhi n (l(l + n - 2)) = l` for all `l : ℕ`,
     `Tendsto (bernsteinPhi n) atTop atTop`, and alternating higher derivatives
     `0 < (-1)^(k - 1) * iteratedDeriv k (bernsteinPhi n) lam` for all `k ≥ 1` and `lam > 0`
     (complete monotonicity of `Φ_n'`).
   * Exact Laplace–Bernstein subordination `bernsteinPhi_laplace_subordination` connecting
     `SphericalLaplace.density (((n - 2)/2)) t` (`Knopf 1987 Lemma 2`) to `exp(-t Φ_n(lam))`,
     endpoint `L^∞` norm `= 1 = ∞'` across `chordalCapMaximal`, `sphericalHeatMaximal`, and
     `ballPoissonMaximal`, and constant-`1` harmonic subordination `u* ≤ ℋ*`.
2. **Unconditional Dimension-Free Antipodal-Hole Cap Witness (`§2`, `Proposition 2.3`):**
   * For every `n ≥ 2`, `x ∈ S^{n-1}`, and `1 < p < ∞`, proves existence of a concrete closed
     chordal cap `A_p = ClosedCaps.closed x r_p` (`r_p ∈ Ioo 0 2`) of exact fractional surface
     measure `σ(A_p) / σ(S^{n-1}) = 1 - 1 / p`, and proves unconditionally that
     `‖ℳ_{S^{n-1}} 1_{A_p}‖_{L^p} / ‖1_{A_p}‖_{L^p} ≥ (1 + (1/p)(1 - 1/p)^{p-1})^{1/p} > 1`,
     attaining `√5 / 2` at `p = 2` uniformly across all dimensions `n ≥ 2`.
3. **Exact Spherical `L^p` Norm Dichotomy (`= p'` on `S¹` vs. `> p'` on `S^{n-1}`, `n ≥ 3`, `§3`, `Theorem 2.2`):**
   * Combines the unconditional tangent-hyperplane `L^p` transfer
     `TangentPlaneTransfer.euclidean_Lp_le_spherical_Lp` (`‖ℳ_{S^{n-1}}‖_{p→p} ≥ ‖ℳ_{ℝ^{n-1}}‖_{p→p}`)
     with transparent `Prop` interfaces for the circular Rising-Sun `S¹` upper bound and Euclidean
     `L^p` lower bounds to establish `= p / (p - 1)` at `n = 2` vs. `> p / (p - 1)` for all `n ≥ 3`,
     alongside the unconditional simultaneous lower bound
     `max(‖ℳ_{ℝ^{n-1}}‖_{p→p}, (1 + (1/p)(1 - 1/p)^{p-1})^{1/p}) ≤ ‖ℳ_{S^{n-1}}‖_{p→p}`.
-/
import TangentPlaneTransfer
import ZeroMass
import AngularHeat
import ClosedCaps
import PoissonKernelMass

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace Real
open scoped NNReal ENNReal Topology

namespace SphericalLpDichotomy

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## 1. Shifted Bernstein Function `Φ_n` and Radial Ball-Poisson Subordination -/

/-- Shifted Bernstein spectral function `Φ_n(λ) = √(λ + ((n - 2)/2)²) - (n - 2)/2`
linking the Laplace–Beltrami eigenvalues `λ_l = l(l + n - 2)` on `S^{n-1}` to the homogeneous
harmonic ball-Poisson exponents `l`. -/
def bernsteinPhi (n : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (lam + (((n : ℝ) - 2) / 2) ^ 2) - ((n : ℝ) - 2) / 2

theorem bernsteinPhi_zero {n : ℕ} (hn : 2 ≤ n) :
    bernsteinPhi n 0 = 0 := by
  unfold bernsteinPhi
  have ha : 0 ≤ ((n : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [zero_add, Real.sqrt_sq ha, sub_self]

theorem bernsteinPhi_nonneg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ bernsteinPhi n lam := by
  unfold bernsteinPhi
  have ha : 0 ≤ ((n : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : (((n : ℝ) - 2) / 2) ^ 2 ≤ lam + (((n : ℝ) - 2) / 2) ^ 2 := by linarith
  have hsq := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq ha] at hsq
  linarith

/-- **Exact Eigenvalue Identity (`Φ_n(l(l + n - 2)) = l`):**
For every `n ≥ 2` and degree `l : ℕ`, `bernsteinPhi n` maps the spherical Laplace–Beltrami
eigenvalue `l(l + n - 2)` on `S^{n-1}` to `l`. -/
theorem bernsteinPhi_eigenvalue {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    bernsteinPhi n ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 2)) = (l : ℝ) := by
  unfold bernsteinPhi
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ (l : ℝ) + ((n : ℝ) - 2) / 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hsq : (l : ℝ) * ((l : ℝ) + (n : ℝ) - 2) + (((n : ℝ) - 2) / 2) ^ 2 =
      ((l : ℝ) + ((n : ℝ) - 2) / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hpos]
  ring

/-- `bernsteinPhi n` is unbounded as `λ → +∞` (`Tendsto (bernsteinPhi n) atTop atTop`). -/
theorem bernsteinPhi_tendsto_atTop (n : ℕ) :
    Tendsto (bernsteinPhi n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let a := ((n : ℝ) - 2) / 2
  let M := max (b + a) 0
  refine ⟨M ^ 2, fun lam hlam => ?_⟩
  unfold bernsteinPhi
  change b ≤ Real.sqrt (lam + a ^ 2) - a
  have hM0 : 0 ≤ M := le_max_right _ _
  have hle : M ^ 2 ≤ lam + a ^ 2 := by nlinarith [sq_nonneg a]
  have hsq := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq hM0] at hsq
  have hbM : b + a ≤ M := le_max_left _ _
  linarith

/-- Positive rational prefactor `(2k - 3)!! / 2^k` in `(-1)^{k-1} Φ_n^{(k)}(λ)`. -/
def bernsteinDerivCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | k + 2 => ((k : ℝ) + 1 / 2) * bernsteinDerivCoeff (k + 1)

theorem bernsteinDerivCoeff_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < bernsteinDerivCoeff k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [bernsteinDerivCoeff]
    | succ r =>
      simp only [bernsteinDerivCoeff]
      exact mul_pos (by positivity) (ih (by omega))

private theorem iteratedDeriv_bernsteinPhi_succ (n m : ℕ) :
    ∀ lam : ℝ, 0 < lam →
      iteratedDeriv (m + 1) (bernsteinPhi n) lam =
        (-1 : ℝ) ^ m * bernsteinDerivCoeff (m + 1) *
          (lam + (((n : ℝ) - 2) / 2) ^ 2) ^ ((1 / 2 : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
  let a := ((n : ℝ) - 2) / 2
  induction m with
  | zero =>
    intro lam hlam
    have hpos : 0 < lam + a ^ 2 := by nlinarith [sq_nonneg a]
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (bernsteinPhi n) (1 / (2 * Real.sqrt (lam + a ^ 2))) lam := by
      unfold bernsteinPhi
      change HasDerivAt (fun u : ℝ => Real.sqrt (u + a ^ 2) - a) _ lam
      simpa using (((hasDerivAt_id lam).add_const (a ^ 2)).sqrt hpos.ne').sub_const a
    rw [hd.deriv]
    simp only [pow_zero, one_mul, bernsteinDerivCoeff, zero_add, Nat.cast_one]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    ring
  | succ r ih =>
    intro lam hlam
    have hpos : 0 < lam + a ^ 2 := by nlinarith [sq_nonneg a]
    have hev : iteratedDeriv (r + 1) (bernsteinPhi n) =ᶠ[𝓝 lam]
        fun u : ℝ => (-1 : ℝ) ^ r * bernsteinDerivCoeff (r + 1) *
          (u + a ^ 2) ^ ((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)) := by
      filter_upwards [lt_mem_nhds hlam] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_pow : HasDerivAt
        (fun u : ℝ => (u + a ^ 2) ^ ((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)))
        (((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)) *
          (lam + a ^ 2) ^ (((1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ)) - 1)) lam := by
      simpa using ((hasDerivAt_id lam).add_const (a ^ 2)).rpow_const (Or.inl hpos.ne')
    have hd := hd_pow.const_mul ((-1 : ℝ) ^ r * bernsteinDerivCoeff (r + 1))
    rw [hd.deriv]
    simp only [bernsteinDerivCoeff, pow_succ, Nat.cast_add, Nat.cast_one]
    have hexp_eq : ((1 / 2 : ℝ) - ((r : ℝ) + 1)) - 1 = (1 / 2 : ℝ) - ((r : ℝ) + 1 + 1) := by ring
    rw [hexp_eq]
    ring

/-- **Complete Monotonicity of `Φ_n'` (`(-1)^{k-1} Φ_n^{(k)}(λ) > 0`):**
For every `n : ℕ`, every derivative order `k ≥ 1`, and every `λ > 0`, `bernsteinPhi n` has
strictly alternating derivatives `0 < (-1)^{k-1} * iteratedDeriv k (bernsteinPhi n) λ`. -/
theorem bernsteinPhi_complete_monotone_deriv (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < (-1 : ℝ) ^ (k - 1) * iteratedDeriv k (bernsteinPhi n) lam := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, iteratedDeriv_bernsteinPhi_succ n m lam hlam]
  have hsign : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * bernsteinDerivCoeff (m + 1)) =
      bernsteinDerivCoeff (m + 1) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← mul_assoc, hsign]
  have hpos_base : 0 < lam + (((n : ℝ) - 2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (((n : ℝ) - 2) / 2)]
  exact mul_pos (bernsteinDerivCoeff_pos (by omega)) (Real.rpow_pos_of_pos hpos_base _)

/-- **Exact Laplace–Bernstein Subordination Identity (`Theorem 2.1`, Step 3):**
For every `n ≥ 2`, `t > 0`, and `λ ≥ 0`, the Laplace transform of the inverse-Gaussian subordination density
`SphericalLaplace.density ((n - 2) / 2) t` equals `exp(-t * bernsteinPhi n λ)`. -/
theorem bernsteinPhi_laplace_subordination {n : ℕ} (_hn : 2 ≤ n)
    {t : ℝ} (ht : 0 < t) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫ u in Ioi (0 : ℝ),
      SphericalLaplace.density (((n : ℝ) - 2) / 2) t u * Real.exp (-lam * u)) =
      Real.exp (-t * bernsteinPhi n lam) := by
  let a := ((n : ℝ) - 2) / 2
  have hnn : 0 ≤ a ^ 2 - (-lam) := by nlinarith [sq_nonneg a]
  have htr := SphericalLaplace.closed_scalar_transform (a := a) (l := t) (b := -lam) ht hnn
  have harg : a ^ 2 - (-lam) = lam + a ^ 2 := by ring
  simpa [bernsteinPhi, a, harg] using htr

/-- The radial unit-ball Poisson maximal operator `u*` on `S^{n-1}` (`n ≥ 2`; cf. Knopf 1986, p. 105). -/
def ballPoissonMaximal (n : ℕ) (f : sphere (0 : E n) 1 → ℂ)
    (x : sphere (0 : E n) 1) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : r ∈ Ico (0 : ℝ) 1,
    ‖∫ y, (SpherePoisson.kernel r x y : ℂ) * f y ∂(volume : Measure (E n)).toSphere‖ₑ

/-- **Pointwise Subordination of `u*` by `ℋ*` on All Finite Spherical-Harmonic Sums:**
For every `m ≥ 1`, finite harmonic datum `A : SphericalHarmonics.FiniteHeatData m ι`, `x ∈ S^m`,
`t > 0`, and uniform bound `M` on `{|A.temperature s x| : s > 0}`, the radial ball-Poisson value at
radius `r = exp(-t)` satisfies `|SpherePoisson.extension (A.temperature 0) (exp(-t)) x| ≤ M`. -/
theorem ballPoisson_subordinated_to_heat {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (A : SphericalHarmonics.FiniteHeatData m ι) (x : SpherePoisson.S (m + 1))
    {t M : ℝ} (ht : 0 < t) (hM : ∀ s : ℝ, 0 < s → |A.temperature s x| ≤ M) :
    |SpherePoisson.extension (fun y => A.temperature 0 y) (Real.exp (-t)) x| ≤ M := by
  let a : ℝ := (((m + 1 : ℕ) : ℝ) - 2) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [a]; push_cast; linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 zero_lt_one)
  have hsub := (SphericalHarmonics.classical_heat_subordination hm A.terms A.degree A.mode
    A.harmonic A.homogeneous x ht).2
  have heqn : SpherePoisson.extension (fun y => A.temperature 0 y) (Real.exp (-t)) x =
      ∫ u in Ioi (0 : ℝ), SphericalLaplace.density a t u * A.temperature u x := by
    simpa [SphericalHarmonics.FiniteHeatData.temperature_zero,
      SphericalHarmonics.FiniteHeatData.temperature, a] using hsub
  rw [heqn]
  have hint_prod : IntegrableOn
      (fun u => SphericalLaplace.density a t u * A.temperature u x) (Ioi (0 : ℝ)) := by
    simpa [a, Nat.cast_add, Nat.cast_one] using A.weighted_temperature_integrable hm x ht
  have hint_dens : IntegrableOn (fun u => SphericalLaplace.density a t u) (Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero ((SphericalLaplace.all_mass ha ht).trans_ne one_ne_zero)
  calc
    |∫ u in Ioi (0 : ℝ), SphericalLaplace.density a t u * A.temperature u x|
      ≤ ∫ u in Ioi (0 : ℝ), |SphericalLaplace.density a t u * A.temperature u x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), SphericalLaplace.density a t u * M := by
        refine setIntegral_mono_ae_restrict hint_prod.abs (hint_dens.mul_const M) ?_
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u (hu : 0 < u)
        have hdp : 0 ≤ SphericalLaplace.density a t u :=
          (SphericalLaplace.positive_density ht hu a).le
        rw [abs_mul, abs_of_nonneg hdp]
        exact mul_le_mul_of_nonneg_left (hM u hu) hdp
    _ = M := by
        rw [integral_mul_const, SphericalLaplace.all_mass ha ht, one_mul]

/-- **Exact `L^∞(S^{n-1})` Endpoint (`= 1 = ∞'`) for `ballPoissonMaximal`, `sphericalHeatMaximal`,
and `chordalCapMaximal`:** -/
theorem maximal_operators_const_one {n : ℕ} (hn : 2 ≤ n) (x : sphere (0 : E n) 1) :
    ballPoissonMaximal n (fun _ => (1 : ℂ)) x = 1 ∧
      SphericalMaximal.sphericalHeatMaximal hn (fun _ => (1 : ℂ)) x = 1 ∧
      SphericalMaximal.chordalCapMaximal n (fun _ => (1 : ℂ)) x = 1 := by
  let σ := (volume : Measure (E n)).toSphere
  refine ⟨?_, ?_, ?_⟩
  · unfold ballPoissonMaximal
    apply le_antisymm
    · apply iSup₂_le; intro r hr
      simp only [mul_one]
      have hcast : (∫ y, (SpherePoisson.kernel r x y : ℂ) ∂σ) =
          ((∫ y, SpherePoisson.kernel r x y ∂σ : ℝ) : ℂ) := integral_ofReal
      rw [hcast, SpherePoisson.row_mass hn hr x]
      simp
    · refine le_iSup₂_of_le 0 ⟨le_rfl, zero_lt_one⟩ ?_
      simp only [mul_one]
      have hcast : (∫ y, (SpherePoisson.kernel 0 x y : ℂ) ∂σ) =
          ((∫ y, SpherePoisson.kernel 0 x y ∂σ : ℝ) : ℂ) := integral_ofReal
      rw [hcast, SpherePoisson.row_mass hn ⟨le_rfl, zero_lt_one⟩ x]
      simp
  · rw [SphericalMaximal.sphericalHeatMaximal_eq_pure hn]
    apply le_antisymm
    · apply iSup₂_le; intro t ht
      simp only [mul_one]
      have hcast : (∫ y, (SphericalMaximal.pureHeatKernel n t x y : ℂ) ∂σ) =
          ((∫ y, SphericalMaximal.pureHeatKernel n t x y ∂σ : ℝ) : ℂ) := integral_ofReal
      rw [hcast, (SphericalMaximal.pureHeatKernel_properties hn ht).2.2.1 x]
      simp
    · refine le_iSup₂_of_le 1 zero_lt_one ?_
      simp only [mul_one]
      have hcast : (∫ y, (SphericalMaximal.pureHeatKernel n 1 x y : ℂ) ∂σ) =
          ((∫ y, SphericalMaximal.pureHeatKernel n 1 x y ∂σ : ℝ) : ℂ) := integral_ofReal
      rw [hcast, (SphericalMaximal.pureHeatKernel_properties hn zero_lt_one).2.2.1 x]
      simp
  · unfold SphericalMaximal.chordalCapMaximal
    apply le_antisymm
    · apply iSup₂_le; intro r ⟨hr0, hr2⟩
      obtain ⟨_, hpos, hfin⟩ := SphericalMaximal.closed_measure_pos hn x hr0 hr2
      simp only [eNorm_one, setLIntegral_one]
      change (ClosedCaps.sigma n (ClosedCaps.closed x r))⁻¹ *
        ClosedCaps.sigma n (ClosedCaps.closed x r) ≤ 1
      rw [ENNReal.inv_mul_cancel hpos.ne' hfin]
    · refine le_iSup₂_of_le 1 ⟨zero_lt_one, by norm_num⟩ ?_
      obtain ⟨_, hpos, hfin⟩ := SphericalMaximal.closed_measure_pos hn x zero_lt_one (by norm_num)
      simp only [eNorm_one, setLIntegral_one]
      change 1 ≤ (ClosedCaps.sigma n (ClosedCaps.closed x 1))⁻¹ *
        ClosedCaps.sigma n (ClosedCaps.closed x 1)
      rw [ENNReal.inv_mul_cancel hpos.ne' hfin]

/-! ## 2. Unconditional Antipodal-Hole Cap Witness (`Proposition 2.3`) -/

/-- Explicit dimension-free antipodal-hole `L^p` enhancement factor
`1 + (1 / p) * (1 - 1 / p) ^ (p - 1)`. -/
def antipodalCapFactor (p : ℝ) : ℝ :=
  1 + (1 / p) * (1 - 1 / p) ^ (p - 1)

theorem one_lt_antipodalCapFactor {p : ℝ} (hp : 1 < p) :
    1 < antipodalCapFactor p := by
  unfold antipodalCapFactor
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbase : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  have hprod : 0 < (1 / p) * (1 - 1 / p) ^ (p - 1) :=
    mul_pos (div_pos zero_lt_one hp0) (Real.rpow_pos_of_pos hbase _)
  linarith

theorem one_lt_antipodalCapFactor_rpow {p : ℝ} (hp : 1 < p) :
    1 < (antipodalCapFactor p) ^ (1 / p) :=
  Real.one_lt_rpow (one_lt_antipodalCapFactor hp) (div_pos zero_lt_one (zero_lt_one.trans hp))

/-- At `p = 2`, the dimension-free cap witness ratio equals `√5 / 2` across all `n ≥ 2`. -/
theorem antipodalCapFactor_at_two :
    (antipodalCapFactor 2) ^ (1 / (2 : ℝ)) = Real.sqrt 5 / 2 := by
  have hval : antipodalCapFactor 2 = 5 / 4 := by
    unfold antipodalCapFactor
    norm_num
  rw [hval, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem closedCap_two_eq_univ {n : ℕ} (x : sphere (0 : E n) 1) :
    ClosedCaps.closed x 2 = univ := by
  ext y
  simp only [ClosedCaps.closed, mem_ofPred_eq, mem_univ, iff_true]
  calc
    ‖(y : E n) - (x : E n)‖ ≤ ‖(y : E n)‖ + ‖(x : E n)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [ConeSurface.unit_norm, ConeSurface.unit_norm]
    _ = 2 := by norm_num

/-- **Existence of the Antipodal-Hole Witness Cap `A_p` (`σ(A_p) / σ(S^{n-1}) = 1 - 1 / p`):**
For every `n ≥ 2`, pole `x ∈ S^{n-1}`, and `1 < p < ∞`, there exists a chordal radius
`r ∈ Ioo (0 : ℝ) 2` such that `σ.real (ClosedCaps.closed x r) = (1 - 1 / p) * σ.real univ`. -/
theorem exists_closedCap_fractional_measure {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : E n) 1) {p : ℝ} (hp : 1 < p) :
    ∃ r ∈ Ioo (0 : ℝ) 2,
      ((volume : Measure (E n)).toSphere).real (ClosedCaps.closed x r) =
        (1 - 1 / p) * ((volume : Measure (E n)).toSphere).real univ := by
  let σ := (volume : Measure (E n)).toSphere
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfrac_pos : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hfrac_lt1 : 1 - 1 / p < 1 := by linarith [div_pos zero_lt_one hp0]
  have htot_pos : 0 < σ.real univ := by
    rw [ConeSurface.total (by omega : 1 ≤ n)]
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos pi_pos _))
      (Real.Gamma_pos_of_pos (by positivity))
  have hf0 : SphericalCapBounds.sphericalCapMeasure n 0 = 0 := by
    rw [← ClosedCaps.formula hn x le_rfl (by norm_num : (0 : ℝ) ≤ 2)]
    have hc0 : ClosedCaps.closed x 0 = {x} := by
      ext y; simp [ClosedCaps.closed, Subtype.ext_iff, sub_eq_zero]
    rw [hc0, Measure.real, ClosedCaps.singleton_zero hn x, ENNReal.toReal_zero]
  have hf2 : SphericalCapBounds.sphericalCapMeasure n 2 = σ.real univ := by
    rw [← ClosedCaps.formula hn x (by norm_num : (0 : ℝ) ≤ 2) le_rfl, closedCap_two_eq_univ]
  have htgt_mem : (1 - 1 / p) * σ.real univ ∈
      Icc (SphericalCapBounds.sphericalCapMeasure n 0)
        (SphericalCapBounds.sphericalCapMeasure n 2) := by
    rw [hf0, hf2]
    exact ⟨mul_nonneg hfrac_pos.le htot_pos.le,
      (mul_lt_mul_of_pos_right hfrac_lt1 htot_pos).le.trans_eq (one_mul _)⟩
  obtain ⟨r, ⟨hr0, hr2⟩, hr_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    (ClosedCaps.area_continuous n).continuousOn htgt_mem
  have hr_ne0 : r ≠ 0 := by
    intro h0; subst h0
    rw [hf0] at hr_eq
    linarith [mul_pos hfrac_pos htot_pos]
  have hr_ne2 : r ≠ 2 := by
    intro h2; subst h2
    rw [hf2] at hr_eq
    linarith [mul_lt_mul_of_pos_right hfrac_lt1 htot_pos]
  refine ⟨r, ⟨lt_of_le_of_ne hr0 (Ne.symm hr_ne0), lt_of_le_of_ne hr2 hr_ne2⟩, ?_⟩
  rw [ClosedCaps.formula hn x hr0 hr2, hr_eq]

/-- **Proposition 2.3 (`antipodal_hole_cap_Lp_witness`, Unconditional):**
For every `n ≥ 2`, `x ∈ S^{n-1}`, `1 < p < ∞`, and `r ∈ Ioo 0 2` with
`σ.real (ClosedCaps.closed x r) = (1 - 1 / p) * σ.real univ`, the cap indicator
`f = (ClosedCaps.closed x r).indicator 1` satisfies
`(1 + (1 / p) * (1 - 1 / p) ^ (p - 1)) * ∫⁻ ‖f‖ₑ ^ p dσ ≤ ∫⁻ (ℳ_{S^{n-1}} f) ^ p dσ`. -/
theorem antipodal_hole_cap_Lp_witness {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : E n) 1) {p r : ℝ} (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 2)
    (harea : ((volume : Measure (E n)).toSphere).real (ClosedCaps.closed x r) =
      (1 - 1 / p) * ((volume : Measure (E n)).toSphere).real univ) :
    let σ := (volume : Measure (E n)).toSphere
    let A := ClosedCaps.closed x r
    let f : sphere (0 : E n) 1 → ℂ := A.indicator (fun _ => 1)
    Integrable f σ ∧
      0 < (∫⁻ y, ‖f y‖ₑ ^ p ∂σ) ∧
      (∫⁻ y, ‖f y‖ₑ ^ p ∂σ) ≠ ⊤ ∧
      ENNReal.ofReal (antipodalCapFactor p) * (∫⁻ y, ‖f y‖ₑ ^ p ∂σ) ≤
        ∫⁻ y, (SphericalMaximal.chordalCapMaximal n f y) ^ p ∂σ := by
  intro σ A f
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfrac_pos : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hA_meas : MeasurableSet A := by
    dsimp only [A]
    rw [SphericalMaximal.closed_eq_closedBall]
    exact measurableSet_closedBall
  obtain ⟨hA_real_pos, hA_pos, hA_fin⟩ := SphericalMaximal.closed_measure_pos hn x hr.1 hr.2.le
  have htot_fin : σ univ ≠ ⊤ := measure_ne_top σ univ
  have hf_int : Integrable f σ :=
    (integrable_const (1 : ℂ)).indicator hA_meas
  have hnorm_p : ∀ y : sphere (0 : E n) 1, ‖f y‖ₑ ^ p = A.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ A <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp0]
  have hLp_A : (∫⁻ y, ‖f y‖ₑ ^ p ∂σ) = σ A := by
    simp_rw [hnorm_p]
    rw [lintegral_indicator hA_meas, setLIntegral_one]
  -- Pointwise lower bound `= 1` on `ConeSurface.cap x r` (`=ᵐ[σ] A` by `ClosedCaps.sphere_edge`):
  have h_on_open : ∀ y ∈ ConeSurface.cap x r,
      (1 : ℝ≥0∞) ≤ SphericalMaximal.chordalCapMaximal n f y := by
    intro y hy
    change ‖(y : E n) - (x : E n)‖ < r at hy
    let δ := r - ‖(y : E n) - (x : E n)‖
    have hδ_pos : 0 < δ := sub_pos.mpr hy
    have hδ_le2 : δ ≤ 2 := by linarith [hr.2, norm_nonneg ((y : E n) - (x : E n))]
    have hsub : ClosedCaps.closed y δ ⊆ A := by
      intro z hz
      change ‖(z : E n) - (y : E n)‖ ≤ δ at hz
      change ‖(z : E n) - (x : E n)‖ ≤ r
      have htri := norm_add_le ((z : E n) - (y : E n)) ((y : E n) - (x : E n))
      rw [sub_add_sub_cancel] at htri
      linarith
    obtain ⟨_, hpos_y, hfin_y⟩ := SphericalMaximal.closed_measure_pos hn y hδ_pos hδ_le2
    refine le_iSup₂_of_le δ ⟨hδ_pos, hδ_le2⟩ ?_
    have hint_eq : (∫⁻ z in ClosedCaps.closed y δ, ‖f z‖ₑ ∂σ) = σ (ClosedCaps.closed y δ) := by
      have heq1 : ∀ z ∈ ClosedCaps.closed y δ, ‖f z‖ₑ = 1 := fun z hz => by
        simp [f, indicator_of_mem (hsub hz)]
      rw [setLIntegral_congr_fun
        (SphericalMaximal.closed_eq_closedBall y δ ▸ measurableSet_closedBall) heq1,
        setLIntegral_one]
    change 1 ≤ (ClosedCaps.sigma n (ClosedCaps.closed y δ))⁻¹ *
      ∫⁻ z in ClosedCaps.closed y δ, ‖f z‖ₑ ∂σ
    rw [hint_eq]
    exact le_of_eq (ENNReal.inv_mul_cancel hpos_y.ne' hfin_y).symm
  -- Global lower bound `≥ 1 - 1 / p` everywhere on `S^{n-1}` from the full-sphere cap `t = 2`:
  have h_global : ∀ y : sphere (0 : E n) 1,
      ENNReal.ofReal (1 - 1 / p) ≤ SphericalMaximal.chordalCapMaximal n f y := by
    intro y
    refine le_iSup₂_of_le 2 ⟨by norm_num, le_rfl⟩ ?_
    change ENNReal.ofReal (1 - 1 / p) ≤
      (σ (ClosedCaps.closed y 2))⁻¹ * ∫⁻ z in ClosedCaps.closed y 2, ‖f z‖ₑ ∂σ
    rw [closedCap_two_eq_univ, setLIntegral_univ]
    have hint_f : (∫⁻ z, ‖f z‖ₑ ∂σ) = σ A := by
      have hn1 : (fun z => ‖f z‖ₑ) = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext z; by_cases hz : z ∈ A <;> simp [f, hz]
      rw [hn1, lintegral_indicator hA_meas, setLIntegral_one]
    rw [hint_f]
    have hσA_eq : σ A = ENNReal.ofReal (1 - 1 / p) * σ univ := by
      rw [← ENNReal.ofReal_toReal hA_fin, ← ENNReal.ofReal_toReal htot_fin]
      change ENNReal.ofReal (σ.real A) = ENNReal.ofReal (1 - 1 / p) * ENNReal.ofReal (σ.real univ)
      rw [harea, ENNReal.ofReal_mul hfrac_pos.le]
    obtain ⟨_, htot_pos, _⟩ :=
      SphericalMaximal.closed_measure_pos hn y (by norm_num : (0 : ℝ) < 2) le_rfl
    rw [closedCap_two_eq_univ] at htot_pos
    have htot_pos' : 0 < σ univ := htot_pos
    rw [hσA_eq, ← mul_assoc, mul_comm (σ univ)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel htot_pos'.ne' htot_fin, mul_one]
  -- Combine on `A` (`=ᵐ ConeSurface.cap x r`) and `Aᶜ`:
  have hae_cap : (A : Set (sphere (0 : E n) 1)) =ᵐ[σ] ConeSurface.cap x r :=
    ClosedCaps.sphere_edge hn x r hr.1.le hr.2.le
  have hint_on_A : σ A ≤ ∫⁻ y in A, (SphericalMaximal.chordalCapMaximal n f y) ^ p ∂σ := by
    rw [measure_congr hae_cap, setLIntegral_congr hae_cap]
    have h1 : ∀ y ∈ ConeSurface.cap x r,
        (1 : ℝ≥0∞) ≤ (SphericalMaximal.chordalCapMaximal n f y) ^ p := fun y hy => by
      simpa using ENNReal.rpow_le_rpow (h_on_open y hy) hp0.le
    have hcap_meas : MeasurableSet (ConeSurface.cap x r) := by
      rw [SphericalMaximal.cap_eq_ball]; exact measurableSet_ball
    exact (setLIntegral_one (ConeSurface.cap x r)).symm.trans_le
      (setLIntegral_mono' hcap_meas h1)
  have hint_on_Ac : ENNReal.ofReal ((1 - 1 / p) ^ p) * σ Aᶜ ≤
      ∫⁻ y in Aᶜ, (SphericalMaximal.chordalCapMaximal n f y) ^ p ∂σ := by
    have h2 : ∀ y ∈ Aᶜ, ENNReal.ofReal ((1 - 1 / p) ^ p) ≤
        (SphericalMaximal.chordalCapMaximal n f y) ^ p := fun y _ => by
      rw [← ENNReal.ofReal_rpow_of_pos hfrac_pos]
      exact ENNReal.rpow_le_rpow (h_global y) hp0.le
    calc
      ENNReal.ofReal ((1 - 1 / p) ^ p) * σ Aᶜ
        = ∫⁻ _ in Aᶜ, ENNReal.ofReal ((1 - 1 / p) ^ p) ∂σ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Aᶜ, (SphericalMaximal.chordalCapMaximal n f y) ^ p ∂σ :=
        setLIntegral_mono' hA_meas.compl h2
  have hAc_real : σ.real Aᶜ = (1 / p) * σ.real univ := by
    have hsum : σ.real A + σ.real Aᶜ = σ.real univ := by
      rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add hA_fin (measure_ne_top σ Aᶜ), measure_add_measure_compl hA_meas]
    linarith [harea]
  have hσA_ofReal : σ A = ENNReal.ofReal ((1 - 1 / p) * σ.real univ) := by
    rw [← harea, Measure.real, ENNReal.ofReal_toReal hA_fin]
  have hσAc_ofReal : σ Aᶜ = ENNReal.ofReal ((1 / p) * σ.real univ) := by
    rw [← hAc_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top σ Aᶜ)]
  refine ⟨hf_int, hLp_A ▸ hA_pos, hLp_A ▸ hA_fin, ?_⟩
  rw [hLp_A, ← lintegral_add_compl _ hA_meas]
  refine le_trans ?_ (add_le_add hint_on_A hint_on_Ac)
  rw [hσA_ofReal, hσAc_ofReal]
  have htot_nn : 0 ≤ σ.real univ := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hfrac_pos.le p),
    ← ENNReal.ofReal_add (mul_nonneg hfrac_pos.le htot_nn)
      (mul_nonneg (Real.rpow_nonneg hfrac_pos.le p) (mul_nonneg (by positivity) htot_nn)),
    ← ENNReal.ofReal_mul (le_trans zero_le_one (one_lt_antipodalCapFactor hp).le)]
  apply ENNReal.ofReal_le_ofReal
  unfold antipodalCapFactor
  have hrpow_split : (1 - 1 / p) ^ p = (1 - 1 / p) ^ (p - 1) * (1 - 1 / p) := by
    rw [← Real.rpow_add_one hfrac_pos.ne']
    congr 1; ring
  rw [hrpow_split]
  ring_nf
  exact le_rfl

/-- **Unconditional Antipodal-Hole Lower Bound on Every Spherical `L^p` Norm (`n ≥ 2`, `1 < p < ∞`):** -/
theorem spherical_Lp_bound_ge_antipodalCapFactor {n : ℕ} (hn : 2 ≤ n)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hSph_Lp : ∀ f : sphere (0 : E n) 1 → ℂ,
      Integrable f ((volume : Measure (E n)).toSphere) →
      (∫⁻ y, (SphericalMaximal.chordalCapMaximal n f y) ^ p
          ∂(volume : Measure (E n)).toSphere) ≤
        ENNReal.ofReal (C ^ p) *
          ∫⁻ y, ‖f y‖ₑ ^ p ∂(volume : Measure (E n)).toSphere) :
    (antipodalCapFactor p) ^ (1 / p) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let x₀ : sphere (0 : E n) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm]; simp [EuclideanSpace.single]⟩
  obtain ⟨r, hr, harea⟩ := exists_closedCap_fractional_measure hn x₀ hp
  obtain ⟨hf_int, hLp_pos, hLp_fin, hwit⟩ := antipodal_hole_cap_Lp_witness hn x₀ hp hr harea
  have hcomb := hwit.trans (hSph_Lp _ hf_int)
  have hcancel : ENNReal.ofReal (antipodalCapFactor p) ≤ ENNReal.ofReal (C ^ p) := by
    let I_A := ∫⁻ y, ‖(ClosedCaps.closed x₀ r).indicator (fun _ => (1 : ℂ)) y‖ₑ ^ p
      ∂(volume : Measure (E n)).toSphere
    have hmul : (ENNReal.ofReal (antipodalCapFactor p) * I_A) * I_A⁻¹ ≤
        (ENNReal.ofReal (C ^ p) * I_A) * I_A⁻¹ :=
      mul_le_mul_of_nonneg_right hcomb zero_le
    rwa [mul_assoc, ENNReal.mul_inv_cancel hLp_pos.ne' hLp_fin, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hLp_pos.ne' hLp_fin, mul_one] at hmul
  have hreal : antipodalCapFactor p ≤ C ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC p)).mp hcancel
  have hrpow := Real.rpow_le_rpow
    (le_trans zero_le_one (one_lt_antipodalCapFactor hp).le) hreal (div_nonneg zero_le_one hp0.le)
  rwa [← Real.rpow_mul hC, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-! ## 3. Exact Spherical `L^p` Norm Dichotomy (`= p'` on `S¹` vs. `> p'` on `S^{n-1}`, `n ≥ 3`) -/

/-- Strong-`(p, p)` boundedness predicate with constant `C ≥ 0` for `euclideanBallMaximal d`. -/
def IsEuclideanMaximalLpBound (d : ℕ) (p C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ F : E d → ℂ, AEStronglyMeasurable F (volume : Measure (E d)) →
    (∫⁻ x, ‖F x‖ₑ ^ p ∂(volume : Measure (E d))) ≠ ⊤ →
    (∫⁻ x, (TangentPlaneTransfer.euclideanBallMaximal d F x) ^ p ∂(volume : Measure (E d))) ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖F x‖ₑ ^ p ∂(volume : Measure (E d))

/-- Strong-`(p, p)` boundedness predicate with constant `C ≥ 0` for `chordalCapMaximal n`. -/
def IsSphericalMaximalLpBound (n : ℕ) (p C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ f : sphere (0 : E n) 1 → ℂ, Integrable f ((volume : Measure (E n)).toSphere) →
    (∫⁻ y, (SphericalMaximal.chordalCapMaximal n f y) ^ p ∂(volume : Measure (E n)).toSphere) ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ y, ‖f y‖ₑ ^ p ∂(volume : Measure (E n)).toSphere

/-- Any `L^p(S^{n-1})` bound `C` for `chordalCapMaximal n` (`n ≥ 2`, `1 ≤ p`) is also an
`L^p(S^{n-1})` bound `C` for `sphericalHeatMaximal`. -/
theorem sphericalHeat_Lp_le_chordal_Lp {n : ℕ} (hn : 2 ≤ n) {p C : ℝ}
    (hp : 1 ≤ p) (hSph : IsSphericalMaximalLpBound n p C)
    (f : sphere (0 : E n) 1 → ℂ) (hf : Integrable f ((volume : Measure (E n)).toSphere)) :
    (∫⁻ y, (SphericalMaximal.sphericalHeatMaximal hn f y) ^ p
        ∂(volume : Measure (E n)).toSphere) ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ y, ‖f y‖ₑ ^ p ∂(volume : Measure (E n)).toSphere := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  refine (lintegral_mono fun y => ?_).trans (hSph.2 f hf)
  exact ENNReal.rpow_le_rpow (SphericalMaximal.sphericalHeatMaximal_le_chordalCapMaximal hn f hf y) hp0

/-- **Unconditional Tangent-Hyperplane `L^p` Transfer (`Theorem 2.2(1)`):**
For every `n ≥ 2` and `1 ≤ p < ∞`, `IsSphericalMaximalLpBound n p C` implies
`IsEuclideanMaximalLpBound (n - 1) p C` with constant `1`. -/
theorem spherical_Lp_bound_transfers_to_euclidean {n : ℕ} (hn : 2 ≤ n) {p C : ℝ}
    (hp : 1 ≤ p) (hSph : IsSphericalMaximalLpBound n p C) :
    IsEuclideanMaximalLpBound (n - 1) p C := by
  cases n with
  | zero => omega
  | succ d =>
    cases d with
    | zero => omega
    | succ m =>
      refine ⟨hSph.1, fun F hF_meas hF_Lp => ?_⟩
      exact TangentPlaneTransfer.euclidean_Lp_le_spherical_Lp (by omega : 1 ≤ m + 1) hp hSph.1
        hSph.2 F hF_meas hF_Lp

/-- **Unconditional Simultaneous Lower Bound on Spherical `L^p` Norms:**
Every `L^p(S^{n-1})` bound `C` (`n ≥ 2`, `1 < p < ∞`) simultaneously bounds the Euclidean ball
maximal operator on `ℝ^{n-1}` AND satisfies `(1 + (1/p)(1 - 1/p)^{p-1})^{1/p} ≤ C`. -/
theorem spherical_Lp_unconditional_lower_bounds {n : ℕ} (hn : 2 ≤ n) {p C : ℝ}
    (hp : 1 < p) (hSph : IsSphericalMaximalLpBound n p C) :
    IsEuclideanMaximalLpBound (n - 1) p C ∧ (antipodalCapFactor p) ^ (1 / p) ≤ C :=
  ⟨spherical_Lp_bound_transfers_to_euclidean hn hp.le hSph,
   spherical_Lp_bound_ge_antipodalCapFactor hn hp hSph.1 hSph.2⟩

/-- Explicit `Prop` interface for the circular Rising-Sun `L^p(S¹)` upper bound `≤ p / (p - 1)`. -/
def CircleRisingSunLpUpper (p : ℝ) : Prop :=
  IsSphericalMaximalLpBound 2 p (p / (p - 1))

/-- Explicit `Prop` interface for the sharp 1D Euclidean Hardy–Littlewood `L^p(ℝ)` lower bound
`‖ℳ_ℝ‖_{p→p} ≥ p / (p - 1)`. -/
def RealLineMaximalLpSharpLower (p : ℝ) : Prop :=
  ∀ C : ℝ, IsEuclideanMaximalLpBound 1 p C → p / (p - 1) ≤ C

/-- Explicit `Prop` interface for the strict `> p / (p - 1)` Euclidean Hardy–Littlewood `L^p(ℝ^d)`
lower bound in dimensions `d ≥ 2` (`CHMNW 2026, Proposition 1.5`). -/
def HigherEuclideanMaximalLpStrictLower (d : ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, p / (p - 1) < c ∧ ∀ C : ℝ, IsEuclideanMaximalLpBound d p C → c ≤ C

/-- **Theorem 2.2(2)–(3) (`spherical_Lp_norm_dichotomy`):**
1. On the circle `S¹` (`n = 2`), for `1 < p < ∞`, under `CircleRisingSunLpUpper p` and
   `RealLineMaximalLpSharpLower p`, `p / (p - 1)` is the **exact** least `L^p(S¹) → L^p(S¹)` bound
   for `chordalCapMaximal 2`.
2. On all higher spheres `S^{n-1}` (`n ≥ 3`), for `1 < p < ∞`, under
   `HigherEuclideanMaximalLpStrictLower (n - 1) p`, there exists `c > p / (p - 1)` such that
   **every** `L^p(S^{n-1}) → L^p(S^{n-1})` bound `C` for `chordalCapMaximal n` satisfies
   `c ≤ C` (`strictly exceeding p' = p / (p - 1)`). -/
theorem spherical_Lp_norm_dichotomy {p : ℝ} (_hp : 1 < p) :
    (CircleRisingSunLpUpper p → RealLineMaximalLpSharpLower p →
      IsSphericalMaximalLpBound 2 p (p / (p - 1)) ∧
        ∀ C : ℝ, IsSphericalMaximalLpBound 2 p C → p / (p - 1) ≤ C) ∧
    (∀ n : ℕ, 3 ≤ n → HigherEuclideanMaximalLpStrictLower (n - 1) p →
      ∃ c : ℝ, p / (p - 1) < c ∧ ∀ C : ℝ, IsSphericalMaximalLpBound n p C → c ≤ C) := by
  constructor
  · intro hUpper hLower1
    refine ⟨hUpper, fun C hSph => ?_⟩
    exact hLower1 C (spherical_Lp_bound_transfers_to_euclidean (by norm_num) _hp.le hSph)
  · intro n hn hHigher
    obtain ⟨c, hc_gt, hc_le⟩ := hHigher
    refine ⟨c, hc_gt, fun C hSph => ?_⟩
    exact hc_le C (spherical_Lp_bound_transfers_to_euclidean (by omega) _hp.le hSph)

end SphericalLpDichotomy
