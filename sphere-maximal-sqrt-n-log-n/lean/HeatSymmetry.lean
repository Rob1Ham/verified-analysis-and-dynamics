/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonKernelMass
noncomputable section
open Set Metric MeasureTheory Real InnerProductSpace CapCoordinates SphericalHarmonics
open scoped NNReal Topology

namespace SpherePoisson

/-- Symmetry of the integral against arbitrary pairs of continuous traces. -/
theorem extension_symmetric {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Ico 0 1)
    (f g : C(S n, ℝ)) :
    (∫ x, extension f r x * g x ∂μ n) = ∫ x, f x * extension g r x ∂μ n := by
  have fi := f.continuous.integrable_of_hasCompactSupport (μ := μ n) (HasCompactSupport.of_compactSpace _)
  have cp := product_integrable hn hr fi
  have gi : Integrable (fun q : S n × S n => g q.1 * (kernel r q.1 q.2 * f q.2)) ((μ n).prod (μ n)) :=
    cp.bdd_mul (g.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall (fun q => g.norm_coe_le_norm q.1))
  calc
    _ = ∫ x, (∫ y, g x * (kernel r x y * f y) ∂μ n) ∂μ n := by
      simp only [integral_const_mul,extension,mul_comm]
    _ = ∫ y, (∫ x, g x * (kernel r x y * f y) ∂μ n) ∂μ n :=
      integral_integral_swap (f := fun x y => g x * (kernel r x y * f y)) gi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      unfold extension
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [symmetry r x y]; ring
end SpherePoisson

namespace SphereExtension
private abbrev σ (m : ℕ) := SpherePoisson.μ (m+1)

/-- Orthogonality follows from the symmetric, geometrically defined Poisson integral
at radius one half; no spherical spectral theorem is assumed. -/
theorem mode_orthogonality {m : ℕ} (hm : 1 ≤ m) {k l : ℕ} (hne : k ≠ l)
    {h g : E (m+1) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hg : HarmonicOnNhd g (ball 0 1))
    (homh : ∀ (r : ℝ) (x : E (m+1)), 0 ≤ r → h (r • x) = r ^ k * h x)
    (homg : ∀ (r : ℝ) (x : E (m+1)), 0 ≤ r → g (r • x) = r ^ l * g x) :
    (∫ x : Surface m, h x * g x ∂σ m) = 0 := by
  let r : ℝ := 1/2
  have rp : r ∈ Ico 0 1 := by norm_num [r]
  have hc := (harmonic_from_ball k hh homh).continuousOn
  have gc := (harmonic_from_ball l hg homg).continuousOn
  let f : SpaceC m := ⟨_, (continuousOn_univ.mp hc).comp continuous_subtype_val⟩
  let u : SpaceC m := ⟨_, (continuousOn_univ.mp gc).comp continuous_subtype_val⟩
  have eq := SpherePoisson.extension_symmetric (n:=m+1) (by omega) rp f u
  change (∫ x : Surface m, SpherePoisson.extension (fun y => h y) r x * g x ∂σ m) =
    ∫ x : Surface m, h x * SpherePoisson.extension (fun y => g y) r x ∂σ m at eq
  simp only [homogeneous_poisson (show 2≤m+1 by omega) k (hc.mono (subset_univ _)) hh homh rp,
    homogeneous_poisson (show 2≤m+1 by omega) l (gc.mono (subset_univ _)) hg homg rp] at eq
  have left (x : Surface m) : r^k*h x*g x = r^k*(h x*g x) := by ring
  have right (x : Surface m) : h x*(r^l*g x) = r^l*(h x*g x) := by ring
  simp only [left,right,integral_const_mul] at eq
  have diff : r^k ≠ r^l := (pow_right_injective₀ (show 0<r by norm_num [r]) (show r ≠ 1 by norm_num [r])).ne hne
  exact (mul_eq_zero.mp (show (r^k-r^l)*(∫ x : Surface m,h x*g x ∂σ m)=0 by linarith)).resolve_left (sub_ne_zero.mpr diff)

/-- Continuous bilinear pairing, expressed using the actual surface integral. -/
def surfacePair {m : ℕ} (f g : SpaceC m) : ℝ := total (inclusion m (f*g))

theorem surfacePair_integral {m : ℕ} (f g : SpaceC m) :
    surfacePair f g = ∫ x, f x*g x ∂σ m := inclusion_total _

private theorem pair_continuous {m : ℕ} :
    Continuous (fun p : SpaceC m × SpaceC m => surfacePair p.1 p.2) :=
  total.continuous.comp ((inclusion m).continuous.comp (continuous_fst.mul continuous_snd))

private theorem pair_sums {m : ℕ} {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (f : ι → SpaceC m) (g : κ → SpaceC m) :
    surfacePair (∑ i ∈ s, a i • f i) (∑ j ∈ u, b j • g j) =
      ∑ i ∈ s, ∑ j ∈ u, (a i * b j) * surfacePair (f i) (g j) := by
  unfold surfacePair
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_left_comm _ _ _

private noncomputable def traceMode {m : ℕ} (A : Data m) (i : A.1) : SpaceC m := by
  classical
  exact if hi : i ∈ A.2.terms then
    ⟨_, (continuousOn_univ.mp (harmonic_from_ball _ (A.2.harmonic i hi) (A.2.homogeneous i hi)).continuousOn).comp continuous_subtype_val⟩
    else 0

private theorem traceMode_apply {m : ℕ} (A : Data m) {i : A.1} (hi : i ∈ A.2.terms) (x : Surface m) :
    traceMode A i x = A.2.mode i x := by simp only [traceMode,dite_eq_left hi, ContinuousMap.coe_mk,Function.comp_apply]

private def weight (m k : ℕ) (t : ℝ≥0) : ℝ := exp (-((k:ℝ)*(k+(m+1)-2))*(t:ℝ))

private theorem observed_expansion {m : ℕ} (t : ℝ≥0) (A : Data m) :
    observedC t A = ∑ i ∈ A.2.terms, weight m (A.2.degree i) t • traceMode A i := by
  ext x
  simp only [observedC_apply, FiniteHeatData.temperature, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i hi => by rw [traceMode_apply A hi]; rfl)

private theorem finite_heat_symmetric {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (A B : Data m) :
    surfacePair (observedC t A) (observedC 0 B) =
      surfacePair (observedC 0 A) (observedC t B) := by
  simp only [observed_expansion, pair_sums]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases e : A.2.degree i = B.2.degree j
  · simp [e,weight]
  · have z : surfacePair (traceMode A i) (traceMode B j) = 0 := by
      simp only [surfacePair_integral,traceMode_apply A hi,traceMode_apply B hj]
      exact mode_orthogonality hm e (A.2.harmonic i hi) (B.2.harmonic j hj)
        (A.2.homogeneous i hi) (B.2.homogeneous j hj)
    simp [z]

/-- The actual spherical heat semigroup is symmetric on all continuous traces.
Both the measure and the semigroup are constructed. -/
theorem heatC_symmetric {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) (f g : SpaceC m) :
    (∫ x, heatC hm t f x * g x ∂σ m) = ∫ x, f x * heatC hm t g x ∂σ m := by
  rw [←surfacePair_integral, ←surfacePair_integral]
  refine (dense_orbitC hm).induction_on₂ (p := fun f g =>
    surfacePair (heatC hm t f) g = surfacePair f (heatC hm t g)) ?_ ?_ f g
  · let left : SpaceC m × SpaceC m → SpaceC m × SpaceC m := fun p => (heatC hm t p.1,p.2)
    let right : SpaceC m × SpaceC m → SpaceC m × SpaceC m := fun p => (p.1,heatC hm t p.2)
    have lc : Continuous left := ((heatC hm t).continuous.comp continuous_fst).prodMk continuous_snd
    have rc : Continuous right := continuous_fst.prodMk ((heatC hm t).continuous.comp continuous_snd)
    let pair : SpaceC m × SpaceC m → ℝ := fun p => surfacePair p.1 p.2
    change IsClosed {p | (pair ∘ left) p = (pair ∘ right) p}
    have pc : Continuous pair := pair_continuous
    exact isClosed_eq (f:=pair ∘ left) (g:=pair ∘ right) (pc.comp lc) (pc.comp rc)
  · intro A B
    simp only [heatC_on_finite]
    exact finite_heat_symmetric hm t A B

end SphereExtension
