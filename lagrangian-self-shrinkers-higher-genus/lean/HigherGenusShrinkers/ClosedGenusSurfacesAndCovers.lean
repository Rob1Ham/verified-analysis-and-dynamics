import HigherGenusShrinkers.WhitneyManifoldShrinkers
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Closed Smooth Oriented Genus-`g` Surfaces `M_g ⊂ ℝ³` and `(g - 1)`-Sheeted Unbranched Covers

Constructs an explicit family of compact, connected, Hausdorff, oriented smooth 2-manifolds
`GenusSurface (g : ℕ) := RegularSurface (surfacePhi g)` in `ℝ³` for **every** integer genus `g ≥ 0`,
together with:

1. **Smooth oriented closed 2-manifold structure for every `g ≥ 0`:**
   - `RegularSurfaceData (surfacePhi g)` (`ChartedSpace E2` and `IsManifold 𝓘(ℝ, E2) ∞`),
   - `CompactSpace (GenusSurface g)` and `ConnectedSpace (GenusSurface g)`,
   - `IsOrientedManifold 2 (GenusSurface g)`.
2. **Canonical Schottky-double genus-`g` planar boundary classification (`g + 1` disjoint circles):**
   Every `GenusSurface g = {(x, y, t) ∈ ℝ³ : t² = surfaceH g x y}` is the Schottky double of the
   compact connected planar domain `{surfaceH g ≥ 0} ⊂ ℝ²` whose boundary `{surfaceH g = 0}` is
   covered by `g + 1` explicit continuous, injective, pairwise-disjoint embedded circles
   `boundaryCircle g : Fin (g + 1) → Metric.sphere (0 : E2) 1 → E2` (giving `χ(M_g) = 2 - 2g`).
3. **Unconditional `(g - 1)`-sheeted smooth unbranched covering pullback (`g ≥ 2`):**
   For every `g ≥ 2`, `coverMap g : GenusSurface g → GenusSurface 2` defined by
   `(x, y, t) ↦ (Re((x + i y)^(g - 1)), Im((x + i y)^(g - 1)), t)` is `ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞`,
   surjective, has exact fiber cardinality `Nat.card {p : GenusSurface g // coverMap g p = q} = g - 1`
   over every `q : GenusSurface 2`, and has everywhere injective chartwise differential—pulling back
   any smooth Lagrangian self-shrinker `(F₂, c)` on `GenusSurface 2` unconditionally to `GenusSurface g`!
-/

noncomputable section

open Classical Set Filter Finset Function
open scoped Manifold Topology ContDiff InnerProductSpace RealInnerProductSpace BigOperators

namespace HigherGenusShrinkers

/-! ## 1. General Ambient Pullback Lemma for Unbranched Local Diffeomorphisms of Regular Surfaces -/

/-- If `π_amb : E3 → E3` is `C^∞`, satisfies `Φ₂ (π_amb q) = Φ₁ q` for all `q : E3`, and has
injective ambient Fréchet derivative `fderiv ℝ π_amb p.1` at every `p : RegularSurface Φ₁`, then
its restriction `π : RegularSurface Φ₁ → RegularSurface Φ₂` is `ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞` and
has injective chartwise differential at every `p : RegularSurface Φ₁`. -/
theorem regularSurface_localDiffeo_of_ambient
    {Φ₁ Φ₂ : E3 → ℝ} [h₁ : RegularSurfaceData Φ₁] [h₂ : RegularSurfaceData Φ₂]
    {π_amb : E3 → E3} (hπ_smooth : ContDiff ℝ ∞ π_amb)
    (hπ_pull : ∀ q : E3, Φ₂ (π_amb q) = Φ₁ q)
    (hπ_inj_amb : ∀ p : RegularSurface Φ₁, Function.Injective (fderiv ℝ π_amb p.1)) :
    let π : RegularSurface Φ₁ → RegularSurface Φ₂ :=
      fun p => ⟨π_amb p.1, by rw [hπ_pull, p.2]⟩
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ π ∧
      ∀ p : RegularSurface Φ₁,
        Function.Injective
          (fderiv ℝ (mChart 2 (π p) ∘ π ∘ (mChart 2 p).symm) (mChart 2 p p)) := by
  intro π
  have hπ_mdiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ π := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_codRestrict_regularSurface
      (contMDiff_of_ambient isOpen_univ (fun _ => mem_univ _) hπ_smooth.contDiffOn).contMDiffOn
      (fun p => by rw [hπ_pull, p.2])
  refine ⟨hπ_mdiff, fun p => ?_⟩
  have hp_src : p ∈ (surfChart p).source := mem_surfChart_source p
  let y0 : E2 := 0
  have h0_tgt : y0 ∈ (surfChart p).target := by
    dsimp [y0]; rw [← surfChart_self p]; exact (surfChart p).map_source hp_src
  have hy_eq : mChart 2 p p = y0 := by
    rw [mChart_regularSurface_apply, surfChart_self]
  rw [hy_eq]
  have hsymm0 : (ambChartOPH p).symm (y0, 0) = p.1 := by
    rw [← surfChart_symm_coe h0_tgt]
    dsimp [y0]
    rw [← surfChart_self p, (surfChart p).left_inv hp_src]
  obtain ⟨hpos_p, hdsymm⟩ := hasFDerivAt_ambChartOPH_symm p h0_tgt
  have hpad : HasFDerivAt (fun z : E2 => (z, (0 : ℝ)))
      (ContinuousLinearMap.inl ℝ E2 ℝ) y0 :=
    (hasFDerivAt_id y0).prodMk (hasFDerivAt_const (0 : ℝ) y0)
  let Dι : E2 →L[ℝ] E3 :=
    ((ambChartEquiv p hpos_p).symm : E2 × ℝ →L[ℝ] E3).comp (ContinuousLinearMap.inl ℝ E2 ℝ)
  have hd_iota : HasFDerivAt (fun z : E2 => (ambChartOPH p).symm (z, 0)) Dι y0 :=
    hdsymm.comp y0 hpad
  have hd_amb : HasFDerivAt π_amb (fderiv ℝ π_amb p.1) ((ambChartOPH p).symm (y0, 0)) := by
    rw [hsymm0]; exact (hπ_smooth.differentiable (by simp) p.1).hasFDerivAt
  have hd_pi_iota : HasFDerivAt (fun z : E2 => π_amb ((ambChartOPH p).symm (z, 0)))
      ((fderiv ℝ π_amb p.1).comp Dι) y0 :=
    hd_amb.comp y0 hd_iota
  have hd_map2 : HasFDerivAt (fun x : E3 => (ambChartMap (π p) x).1)
      ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ambChartDeriv (π p) (π p).1))
      (π_amb ((ambChartOPH p).symm (y0, 0))) := by
    have heq2 : π_amb ((ambChartOPH p).symm (y0, 0)) = (π p).1 := by rw [hsymm0]
    rw [heq2]
    exact (ContinuousLinearMap.fst ℝ E2 ℝ).hasFDerivAt.comp (π p).1
      (hasFDerivAt_ambChartMap (π p) (π p).1)
  have hev : (mChart 2 (π p) ∘ π ∘ (mChart 2 p).symm) =ᶠ[𝓝 y0]
      ((fun x : E3 => (ambChartMap (π p) x).1) ∘
        fun z : E2 => π_amb ((ambChartOPH p).symm (z, 0))) := by
    filter_upwards [(surfChart p).open_target.mem_nhds h0_tgt] with z hz
    simp only [Function.comp_apply, mChart_regularSurface_apply,
      mChart_regularSurface_symm_apply, surfChart_apply, π, surfChart_symm_coe hz]
  have hd_all : HasFDerivAt (mChart 2 (π p) ∘ π ∘ (mChart 2 p).symm)
      (((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ambChartDeriv (π p) (π p).1)).comp
        ((fderiv ℝ π_amb p.1).comp Dι)) y0 :=
    (hd_map2.comp y0 hd_pi_iota).congr_of_eventuallyEq hev
  rw [hd_all.fderiv]
  rw [injective_iff_map_eq_zero]
  intro u hu
  let v : E3 := Dι u
  have hv_eq : ambChartDeriv p p.1 v = (u, 0) := by
    have h1 : (ambChartEquiv p hpos_p : E3 →L[ℝ] E2 × ℝ)
        ((ambChartEquiv p hpos_p).symm (u, (0 : ℝ))) = (u, 0) :=
      (ambChartEquiv p hpos_p).apply_symm_apply (u, (0 : ℝ))
    rw [coe_ambChartEquiv] at h1
    rw [← hsymm0]
    exact h1
  have hv_tan : fderiv ℝ Φ₁ p.1 v = 0 := by
    rw [← inner_grad3]
    have := congrArg Prod.snd hv_eq
    rw [ambChartDeriv_apply] at this
    exact this
  let w : E3 := fderiv ℝ π_amb p.1 v
  have hw_tan : ⟪grad3 Φ₂ (π p).1, w⟫ = 0 := by
    rw [inner_grad3]
    have hpull_eq : Φ₂ ∘ π_amb = Φ₁ := funext hπ_pull
    have hchain := fderiv_comp p.1 (h₂.smooth.differentiable (by simp) (π_amb p.1))
      (hπ_smooth.differentiable (by simp) p.1)
    rw [hpull_eq] at hchain
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L v) hchain.symm
    simpa [w, π, hv_tan] using this
  have hw_fst : (ambChartDeriv (π p) (π p).1 w).1 = 0 := hu
  have hw_zero_pair : ambChartDeriv (π p) (π p).1 w = 0 := by
    apply Prod.ext
    · exact hw_fst
    · rw [ambChartDeriv_apply]; exact hw_tan
  have hw0 : w = 0 :=
    ambChartDeriv_injective (π p) (inner_grad3_self_pos (π p))
      (by rw [hw_zero_pair, map_zero])
  have hv0 : v = 0 := hπ_inj_amb p (by rw [show fderiv ℝ π_amb p.1 v = w from rfl, hw0, map_zero])
  rw [hv0, map_zero] at hv_eq
  exact (congrArg Prod.fst hv_eq).symm

/-! ## 2. Unified Schottky-Double Genus-`g` Surfaces `GenusSurface g ⊂ ℝ³` (`g ≥ 0`) -/

/-- Planar polynomial `h₂(u, v) = (16 - (u² + v²))((u² + v²) - 1)(((u - 5/2)² + v²) - 1/4)` whose
nonnegative domain `{h₂ ≥ 0}` is a compact connected 3-boundary-component planar domain (an
annulus `1 ≤ u² + v² ≤ 16` with one interior disk `(u - 5/2)² + v² < 1/4` removed); its Schottky
double `{t² = h₂(u, v)}` is a closed smooth oriented surface of genus `2`. -/
def h2Planar (u v : ℝ) : ℝ :=
  (16 - (u ^ 2 + v ^ 2)) * ((u ^ 2 + v ^ 2) - 1) * (((u - 5 / 2) ^ 2 + v ^ 2) - 1 / 4)

/-- Real `ℝ`-linear embedding `(x, y) ↦ x + i y` from `E2` to `ℂ`. -/
def e2ToCLM : E2 →L[ℝ] ℂ :=
  (projCoord 0).smulRight (1 : ℂ) + (projCoord 1).smulRight Complex.I

/-- Real `ℝ`-linear projection `(x, y, t) ↦ x + i y` from `E3` to `ℂ`. -/
def e3ToCLM : E3 →L[ℝ] ℂ :=
  (projCoord 0).smulRight (1 : ℂ) + (projCoord 1).smulRight Complex.I

@[simp] theorem e2ToCLM_apply (q : E2) :
    e2ToCLM q = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
  simp [e2ToCLM, projCoord]

@[simp] theorem e3ToCLM_apply (p : E3) :
    e3ToCLM p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  simp [e3ToCLM, projCoord]

/-- Unified planar height polynomial `surfaceH g x y` for every genus `g : ℕ`:
- `g = 0`: `1 - (x² + y²)` (`1` boundary circle),
- `g = 1`: `(9 - (x² + y²))((x² + y²) - 1)` (`2` boundary circles),
- `g ≥ 2`: `h₂(Re((x + i y)^(g - 1)), Im((x + i y)^(g - 1)))` (`(g - 1) + 2 = g + 1` circles). -/
def surfaceH : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => 1 - (x ^ 2 + y ^ 2)
  | 1, x, y => (9 - (x ^ 2 + y ^ 2)) * ((x ^ 2 + y ^ 2) - 1)
  | m' + 2, x, y =>
      let w : ℂ := ((x : ℂ) + (y : ℂ) * Complex.I) ^ (m' + 1)
      h2Planar w.re w.im

/-- Defining polynomial `Φ_g(x, y, t) = t² - surfaceH g x y` of `GenusSurface g ⊂ ℝ³`. -/
def surfacePhi (g : ℕ) (p : E3) : ℝ :=
  p 2 ^ 2 - surfaceH g (p 0) (p 1)

/-- The canonical closed smooth oriented surface `M_g ⊂ ℝ³` of genus `g` (`g : ℕ`). -/
abbrev GenusSurface (g : ℕ) : Type := RegularSurface (surfacePhi g)

@[simp] theorem surfacePhi_zero : surfacePhi 0 = spherePhi := rfl
@[simp] theorem surfacePhi_one : surfacePhi 1 = torusPhi := rfl

@[simp] theorem surfacePhi_two (p : E3) :
    surfacePhi 2 p = p 2 ^ 2 - h2Planar (p 0) (p 1) := by
  simp [surfacePhi, surfaceH]

theorem surfacePhi_add_two (m' : ℕ) (p : E3) :
    surfacePhi (m' + 2) p =
      p 2 ^ 2 - h2Planar ((e3ToCLM p) ^ (m' + 1)).re ((e3ToCLM p) ^ (m' + 1)).im := by
  simp [surfacePhi, surfaceH]

theorem norm_sq_vec2 (q : E2) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Continuous `ℝ`-linear multiplication by `a : ℂ` on `ℂ`. -/
def mulComplexCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

@[simp] theorem mulComplexCLM_apply (a ξ : ℂ) :
    mulComplexCLM a ξ = a * ξ := by
  change ξ • a = a * ξ
  rw [smul_eq_mul, mul_comm]

theorem hasFDerivAt_cpow_real (m : ℕ) (z : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => u ^ m) (mulComplexCLM ((m : ℂ) * z ^ (m - 1))) z :=
  ((hasDerivAt_pow m z).hasFDerivAt).restrictScalars ℝ

/-- Algebraic polar De Moivre formula without `Complex.exp`. -/
theorem cexp_polar_pow (r θ : ℝ) : ∀ m : ℕ,
    (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ m =
      ((r ^ m * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) +
        ((r ^ m * Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, cexp_polar_pow r θ m]
      have hc : Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
          Real.cos ((m : ℝ) * θ) * Real.cos θ - Real.sin ((m : ℝ) * θ) * Real.sin θ := by
        rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring, Real.cos_add]
      have hs : Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ := by
        rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
      rw [hc, hs, pow_succ]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The disk `(u - 5/2)² + v² ≤ 1/4` lies strictly inside the open annulus `4 ≤ u² + v² ≤ 37/4 ⊂ (1, 16)`. -/
lemma hole_inside_annulus {u v : ℝ} (hd : (u - 5 / 2) ^ 2 + v ^ 2 ≤ 1 / 4) :
    4 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ 37 / 4 := by
  have hu_sq : (u - 5 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg v]
  have habs := sq_le_sq.mp hu_sq
  norm_num at habs
  obtain ⟨hu1, hu2⟩ := abs_le.mp habs
  have hv_sq : v ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 5 / 2)]
  constructor <;> nlinarith

/-- Exact characterization of the compact planar domain `{h2Planar u v ≥ 0}`. -/
theorem h2Planar_nonneg_iff (u v : ℝ) :
    0 ≤ h2Planar u v ↔
      1 ≤ u ^ 2 + v ^ 2 ∧ u ^ 2 + v ^ 2 ≤ 16 ∧ 1 / 4 ≤ (u - 5 / 2) ^ 2 + v ^ 2 := by
  constructor
  · intro h
    by_contra hnot
    have hneg : h2Planar u v < 0 := by
      unfold h2Planar
      by_cases hd : (u - 5 / 2) ^ 2 + v ^ 2 < 1 / 4
      · obtain ⟨hr1, hr2⟩ := hole_inside_annulus hd.le
        have h12 : 0 < (16 - (u ^ 2 + v ^ 2)) * ((u ^ 2 + v ^ 2) - 1) := by nlinarith
        exact mul_neg_of_pos_of_neg h12 (by linarith)
      · push Not at hd
        by_cases hr1 : u ^ 2 + v ^ 2 < 1
        · have hd_pos : 1 / 4 < (u - 5 / 2) ^ 2 + v ^ 2 := by
            by_contra hle; push Not at hle
            linarith [(hole_inside_annulus hle).1]
          have h12 : (16 - (u ^ 2 + v ^ 2)) * ((u ^ 2 + v ^ 2) - 1) < 0 := by nlinarith
          exact mul_neg_of_neg_of_pos h12 (by linarith)
        · push Not at hr1
          have hr2 : 16 < u ^ 2 + v ^ 2 := by
            by_contra hle; push Not at hle
            exact hnot ⟨hr1, hle, hd⟩
          have hd_pos : 1 / 4 < (u - 5 / 2) ^ 2 + v ^ 2 := by
            by_contra hle; push Not at hle
            linarith [(hole_inside_annulus hle).2]
          have h12 : (16 - (u ^ 2 + v ^ 2)) * ((u ^ 2 + v ^ 2) - 1) < 0 := by nlinarith
          exact mul_neg_of_neg_of_pos h12 (by linarith)
    linarith
  · rintro ⟨h1, h2, h3⟩
    unfold h2Planar
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem h2Planar_eq_zero_iff (u v : ℝ) :
    h2Planar u v = 0 ↔
      u ^ 2 + v ^ 2 = 1 ∨ u ^ 2 + v ^ 2 = 16 ∨ (u - 5 / 2) ^ 2 + v ^ 2 = 1 / 4 := by
  unfold h2Planar
  simp only [mul_eq_zero]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h1 | h2 | h3)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr (by linarith)

theorem contDiff_h2Planar_pair : ContDiff ℝ ∞ (fun w : ℂ => h2Planar w.re w.im) := by
  have hre : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hd2 : ContDiff ℝ ∞ (fun w : ℂ => (w.re - 5 / 2) ^ 2 + w.im ^ 2) :=
    ((hre.sub (contDiff_const (c := (5 / 2 : ℝ)))).pow 2).add (him.pow 2)
  exact (((contDiff_const (c := (16 : ℝ))).sub hr2).mul
    (hr2.sub (contDiff_const (c := (1 : ℝ))))).mul
    (hd2.sub (contDiff_const (c := (1 / 4 : ℝ))))

theorem hasFDerivAt_h2Planar_complex (w : ℂ) :
    let r2 := w.re ^ 2 + w.im ^ 2
    let d2 := (w.re - 5 / 2) ^ 2 + w.im ^ 2
    let gx := ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.re) +
      ((16 - r2) * (r2 - 1)) * (2 * (w.re - 5 / 2))
    let gy := ((17 - 2 * r2) * (d2 - 1 / 4) + (16 - r2) * (r2 - 1)) * (2 * w.im)
    HasFDerivAt (fun z : ℂ => h2Planar z.re z.im)
      (gx • Complex.reCLM + gy • Complex.imCLM) w := by
  have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hr2 : HasFDerivAt (fun z : ℂ => z.re ^ 2 + z.im ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    refine ((hre.pow 2).add (him.pow 2)).congr_fderiv ?_
    ext z; simp [pow_one]
  have hd2 : HasFDerivAt (fun z : ℂ => (z.re - 5 / 2) ^ 2 + z.im ^ 2)
      ((2 * (w.re - 5 / 2)) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    refine (((hre.sub_const (5 / 2)).pow 2).add (him.pow 2)).congr_fderiv ?_
    ext z; simp [pow_one]
  have hf12 := ((hasFDerivAt_const (16 : ℝ) w).sub hr2).mul (hr2.sub_const 1)
  have hf3 := hd2.sub_const (1 / 4)
  refine (hf12.mul hf3).congr_fderiv ?_
  ext z
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.sub_apply, Pi.mul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

/-- The planar gradient `(gx, gy)` of `h2Planar` never vanishes on `{h2Planar = 0}`. -/
lemma h2Planar_grad_ne_zero {w : ℂ} (hw : h2Planar w.re w.im = 0) :
    let r2 := w.re ^ 2 + w.im ^ 2
    let d2 := (w.re - 5 / 2) ^ 2 + w.im ^ 2
    let gx := ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.re) +
      ((16 - r2) * (r2 - 1)) * (2 * (w.re - 5 / 2))
    let gy := ((17 - 2 * r2) * (d2 - 1 / 4) + (16 - r2) * (r2 - 1)) * (2 * w.im)
    gx ≠ 0 ∨ gy ≠ 0 := by
  intro r2 d2 gx gy
  by_contra hall
  push Not at hall
  rcases hall with ⟨hgx, hgy⟩
  rcases (h2Planar_eq_zero_iff w.re w.im).mp hw with hr1 | hr16 | hd
  · have hr2_eq : r2 = 1 := hr1
    have hd_gt : 1 / 4 < d2 := by
      by_contra hle; push Not at hle
      have := (hole_inside_annulus hle).1; linarith
    have hfac : (17 - 2 * r2) * (d2 - 1 / 4) ≠ 0 := by rw [hr2_eq]; nlinarith
    have hx0 : w.re = 0 := by
      have : ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.re) = 0 := by
        dsimp [gx] at hgx; rw [hr2_eq] at hgx ⊢; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    have hy0 : w.im = 0 := by
      have : ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.im) = 0 := by
        dsimp [gy] at hgy; rw [hr2_eq] at hgy ⊢; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    dsimp [r2] at hr2_eq; rw [hx0, hy0] at hr2_eq; norm_num at hr2_eq
  · have hr2_eq : r2 = 16 := hr16
    have hd_gt : 1 / 4 < d2 := by
      by_contra hle; push Not at hle
      have := (hole_inside_annulus hle).2; linarith
    have hfac : (17 - 2 * r2) * (d2 - 1 / 4) ≠ 0 := by rw [hr2_eq]; nlinarith
    have hx0 : w.re = 0 := by
      have : ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.re) = 0 := by
        dsimp [gx] at hgx; rw [hr2_eq] at hgx ⊢; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    have hy0 : w.im = 0 := by
      have : ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.im) = 0 := by
        dsimp [gy] at hgy; rw [hr2_eq] at hgy ⊢; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    dsimp [r2] at hr2_eq; rw [hx0, hy0] at hr2_eq; norm_num at hr2_eq
  · have hd_eq : d2 = 1 / 4 := hd
    obtain ⟨hb1, hb2⟩ := hole_inside_annulus hd.le
    have hfac : (16 - r2) * (r2 - 1) ≠ 0 := by change 4 ≤ r2 at hb1; change r2 ≤ 37 / 4 at hb2; nlinarith
    have hx0 : w.re - 5 / 2 = 0 := by
      have : ((16 - r2) * (r2 - 1)) * (2 * (w.re - 5 / 2)) = 0 := by
        dsimp [gx] at hgx; rw [hd_eq] at hgx; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    have hy0 : w.im = 0 := by
      have : ((16 - r2) * (r2 - 1)) * (2 * w.im) = 0 := by
        dsimp [gy] at hgy; rw [hd_eq] at hgy; linarith
      have := (mul_eq_zero.mp this).resolve_left hfac; linarith
    dsimp [d2] at hd_eq; rw [hx0, hy0] at hd_eq; norm_num at hd_eq

theorem contDiff_surfacePhi (g : ℕ) : ContDiff ℝ ∞ (surfacePhi g) := by
  rcases g with _ | _ | m'
  · exact contDiff_spherePhi
  · exact contDiff_torusPhi
  · have heq : surfacePhi (m' + 2) = fun p : E3 =>
        p 2 ^ 2 - h2Planar ((e3ToCLM p) ^ (m' + 1)).re ((e3ToCLM p) ^ (m' + 1)).im :=
      funext (surfacePhi_add_two m')
    rw [heq]
    have h2 : ContDiff ℝ ∞ (fun p : E3 => p 2) := (projCoord 2).contDiff
    have hpow : ContDiff ℝ ∞ (fun z : ℂ => z ^ (m' + 1)) :=
      ((contDiff_id (𝕜 := ℂ)).pow (m' + 1)).restrict_scalars ℝ
    have hH : ContDiff ℝ ∞ (fun p : E3 => h2Planar ((e3ToCLM p) ^ (m' + 1)).re
        ((e3ToCLM p) ^ (m' + 1)).im) :=
      contDiff_h2Planar_pair.comp (hpow.comp e3ToCLM.contDiff)
    exact (h2.pow 2).sub hH

/-- **`GenusSurface g` is a `C^∞` Regular Level-Set Surface in `ℝ³` for EVERY `g : ℕ`!** -/
instance instRegularSurfaceDataGenusSurface (g : ℕ) : RegularSurfaceData (surfacePhi g) := by
  rcases g with _ | _ | m'
  · exact instRegularSurfaceDataSphere
  · exact instRegularSurfaceDataTorus
  · refine ⟨contDiff_surfacePhi (m' + 2), fun p hp => ?_⟩
    let m : ℕ := m' + 1
    let z : ℂ := e3ToCLM p.1
    let w : ℂ := z ^ m
    have hphi : p.1 2 ^ 2 = h2Planar w.re w.im := by
      have h := p.2
      rw [surfacePhi_add_two] at h
      exact sub_eq_zero.mp h
    have hH_d := (hasFDerivAt_h2Planar_complex w).comp p.1
      ((hasFDerivAt_cpow_real m z).comp p.1 e3ToCLM.hasFDerivAt)
    have ht_d := (((projCoord 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := p.1)).pow 2)
    have heq_phi : surfacePhi (m' + 2) =
        ((fun q : E3 => (projCoord 2 q) ^ 2) -
          ((fun u : ℂ => h2Planar u.re u.im) ∘ ((fun u : ℂ => u ^ m) ∘ e3ToCLM))) := by
      ext q; exact surfacePhi_add_two m' q
    have hPhi_fderiv := (ht_d.sub hH_d).fderiv
    rw [← heq_phi] at hPhi_fderiv
    have ht0 : p.1 2 = 0 := by
      have h2 : fderiv ℝ (surfacePhi (m' + 2)) p.1 (eCoord 2) = 0 := by
        rw [← inner_grad3, hp, inner_zero_left]
      rw [hPhi_fderiv] at h2
      have he2 : e3ToCLM (eCoord 2) = 0 := by simp [e3ToCLM, projCoord, eCoord]
      have hp2 : projCoord 2 (eCoord 2 : E3) = 1 := by simp [projCoord, eCoord]
      simp [he2, hp2, projCoord] at h2
      exact h2
    have hw0 : h2Planar w.re w.im = 0 := by rw [← hphi, ht0]; ring
    have hnorm_w : 1 ≤ w.re ^ 2 + w.im ^ 2 := ((h2Planar_nonneg_iff w.re w.im).mp (by linarith)).1
    have hw_ne : w ≠ 0 := by
      intro h; rw [h] at hnorm_w; norm_num at hnorm_w
    have hz_ne : z ≠ 0 := by
      intro h; apply hw_ne; dsimp [w, m]; rw [h, zero_pow (Nat.succ_ne_zero m')]
    have hderiv_ne : (m : ℂ) * z ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')) (pow_ne_zero _ hz_ne)
    let r2 := w.re ^ 2 + w.im ^ 2
    let d2 := (w.re - 5 / 2) ^ 2 + w.im ^ 2
    let gx := ((17 - 2 * r2) * (d2 - 1 / 4)) * (2 * w.re) +
      ((16 - r2) * (r2 - 1)) * (2 * (w.re - 5 / 2))
    let gy := ((17 - 2 * r2) * (d2 - 1 / 4) + (16 - r2) * (r2 - 1)) * (2 * w.im)
    have hzero_all : ∀ u : ℂ, (gx • Complex.reCLM + gy • Complex.imCLM) u = 0 := by
      intro u
      let ξ : ℂ := u / ((m : ℂ) * z ^ (m - 1))
      let v : E3 := vec3 ξ.re ξ.im 0
      have hgv : fderiv ℝ (surfacePhi (m' + 2)) p.1 v = 0 := by
        rw [← inner_grad3, hp, inner_zero_left]
      rw [hPhi_fderiv] at hgv
      have hv2 : projCoord 2 v = 0 := by simp [v, projCoord]
      have hev : e3ToCLM v = ξ := by
        simp only [v, e3ToCLM_apply, vec3_zero, vec3_one]
        exact Complex.re_add_im ξ
      have hmul : ((m : ℂ) * z ^ (m - 1)) * ξ = u := mul_div_cancel₀ u hderiv_ne
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, mulComplexCLM_apply,
        hv2, hev, hmul, smul_zero, zero_sub, neg_eq_zero] at hgv
      exact hgv
    have hgx0 := hzero_all 1
    have hgy0 := hzero_all Complex.I
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at hgx0 hgy0
    rcases h2Planar_grad_ne_zero hw0 with hne1 | hne2
    · exact hne1 hgx0
    · exact hne2 hgy0

/-! ## 3. Compactness, Connectedness, and Orientation of `GenusSurface g` for ALL `g : ℕ` -/

/-- **`GenusSurface g` is compact for every `g : ℕ`.** -/
instance instCompactSpaceGenusSurface (g : ℕ) : CompactSpace (GenusSurface g) := by
  rcases g with _ | _ | m'
  · exact instCompactSpaceSphereSurface
  · exact instCompactSpaceTorusSurface
  · rw [← isCompact_univ_iff]
    have hclosed : IsClosed {q : E3 | surfacePhi (m' + 2) q = 0} :=
      isClosed_eq (contDiff_surfacePhi (m' + 2)).continuous continuous_const
    have hsub : {q : E3 | surfacePhi (m' + 2) q = 0} ⊆ Metric.closedBall (0 : E3) 120 := by
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right]
      change q 2 ^ 2 - surfaceH (m' + 2) (q 0) (q 1) = 0 at hq
      set z : ℂ := e3ToCLM q
      set w : ℂ := z ^ (m' + 1)
      have hw_ge : 0 ≤ h2Planar w.re w.im := by
        have : q 2 ^ 2 = h2Planar w.re w.im := by
          simpa [surfaceH, z, w, e3ToCLM_apply] using sub_eq_zero.mp hq
        linarith [sq_nonneg (q 2)]
      obtain ⟨hr1, hr16, _⟩ := (h2Planar_nonneg_iff w.re w.im).mp hw_ge
      have hnorm_w : ‖w‖ ^ 2 ≤ 16 := by
        have : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linarith
      have hnorm_z : ‖z‖ ≤ 4 := by
        by_contra hgt; push Not at hgt
        have h1 : (4 : ℝ) ^ (m' + 1) < ‖z‖ ^ (m' + 1) :=
          pow_lt_pow_left₀ hgt (by norm_num) (Nat.succ_ne_zero m')
        have h2 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m' + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m')
        have h4 : 4 < ‖w‖ := by rw [norm_pow]; linarith
        nlinarith
      have hxy : q 0 ^ 2 + q 1 ^ 2 ≤ 16 := by
        have : q 0 ^ 2 + q 1 ^ 2 = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]; simp [z, Complex.normSq_apply]; ring
        rw [this]; nlinarith [norm_nonneg z]
      have hre_abs : |w.re| ≤ 4 := by
        have hsq : w.re ^ 2 ≤ 4 ^ 2 := by nlinarith [sq_nonneg w.im]
        have habs := sq_le_sq.mp hsq
        norm_num at habs
        exact habs
      obtain ⟨hwre1, hwre2⟩ := abs_le.mp hre_abs
      have hd_ub : (w.re - 5 / 2) ^ 2 + w.im ^ 2 - 1 / 4 ≤ 60 := by
        have : w.im ^ 2 ≤ 16 := by nlinarith [sq_nonneg w.re]
        nlinarith
      have hq2 : q 2 ^ 2 ≤ 13500 := by
        have h1 : q 2 ^ 2 = h2Planar w.re w.im := by
          simpa [surfaceH, z, w, e3ToCLM_apply] using sub_eq_zero.mp hq
        rw [h1]; unfold h2Planar
        have hf1 : 0 ≤ 16 - (w.re ^ 2 + w.im ^ 2) ∧ 16 - (w.re ^ 2 + w.im ^ 2) ≤ 15 := by
          constructor <;> linarith
        have hf2 : 0 ≤ (w.re ^ 2 + w.im ^ 2) - 1 ∧ (w.re ^ 2 + w.im ^ 2) - 1 ≤ 15 := by
          constructor <;> linarith
        have hf3 : 0 ≤ ((w.re - 5 / 2) ^ 2 + w.im ^ 2) - 1 / 4 := by
          linarith [((h2Planar_nonneg_iff w.re w.im).mp hw_ge).2.2]
        have h12 : (16 - (w.re ^ 2 + w.im ^ 2)) * ((w.re ^ 2 + w.im ^ 2) - 1) ≤ 225 := by
          nlinarith
        have h12_nn : 0 ≤ (16 - (w.re ^ 2 + w.im ^ 2)) * ((w.re ^ 2 + w.im ^ 2) - 1) :=
          mul_nonneg hf1.1 hf2.1
        nlinarith
      have hq_norm : ‖q‖ ^ 2 ≤ 120 ^ 2 := by rw [norm_sq_vec3]; linarith
      nlinarith [norm_nonneg q]
    exact isCompact_iff_isCompact_univ.mp
      ((isCompact_closedBall (0 : E3) 120).of_isClosed_subset hclosed hsub)

/-- Basepoint `(1, 0, 0) ∈ GenusSurface g` for every `g : ℕ`. -/
def genusBasepoint (g : ℕ) : GenusSurface g :=
  ⟨vec3 1 0 0, by
    rcases g with _ | _ | m'
    · simp [surfacePhi, surfaceH]
    · simp [surfacePhi, surfaceH]
    · simp [surfacePhi, surfaceH, h2Planar]⟩

/-- **`GenusSurface g` is an oriented `C^∞` 2-manifold for every `g : ℕ`.** -/
theorem isOrientedManifold_genusSurface (g : ℕ) : IsOrientedManifold 2 (GenusSurface g) :=
  isOrientedManifold_regularSurface ⟨genusBasepoint g⟩

/-- Cosine monotonicity helper: moving `τ` linearly from any `α` to `(2 * ⌊α / (2π)⌋ + 1) * π`
never increases `cos τ`. -/
lemma cos_segment_to_odd_pi_le (α s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let k : ℤ := ⌊α / (2 * Real.pi)⌋
    let β : ℝ := (2 * (k : ℝ) + 1) * Real.pi
    Real.cos ((1 - s) * α + s * β) ≤ Real.cos α := by
  intro k β
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_le : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
  have hk_lt : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set δ : ℝ := α - 2 * Real.pi * (k : ℝ)
  have hδ0 : 0 ≤ δ := by
    have := (le_div_iff₀ hpi).mp hk_le; dsimp [δ]; linarith
  have hδ2 : δ ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp hk_lt; dsimp [δ]; linarith
  have hshift1 : Real.cos α = Real.cos δ := by
    have : α = δ + (k : ℤ) * (2 * Real.pi) := by dsimp [δ]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hshift2 : Real.cos ((1 - s) * α + s * β) = Real.cos ((1 - s) * δ + s * Real.pi) := by
    have : (1 - s) * α + s * β = ((1 - s) * δ + s * Real.pi) + (k : ℤ) * (2 * Real.pi) := by
      dsimp [δ, β]; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hshift1, hshift2]
  by_cases hle : δ ≤ Real.pi
  · apply Real.antitoneOn_cos
    · exact ⟨hδ0, hle⟩
    · constructor <;> nlinarith
    · nlinarith
  · push Not at hle
    have hc1 : Real.cos ((1 - s) * δ + s * Real.pi) =
        Real.cos (2 * Real.pi - ((1 - s) * δ + s * Real.pi)) := by
      rw [show 2 * Real.pi - ((1 - s) * δ + s * Real.pi) =
        -((1 - s) * δ + s * Real.pi) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hc2 : Real.cos δ = Real.cos (2 * Real.pi - δ) := by
      rw [show 2 * Real.pi - δ = -δ + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hc1, hc2]
    apply Real.antitoneOn_cos
    · constructor <;> linarith
    · constructor <;> nlinarith
    · nlinarith

/-- Connectedness of the planar Schottky domain `{q : E2 | 0 ≤ surfaceH (m' + 2) (q 0) (q 1)}`. -/
theorem isConnected_planarDomain (m' : ℕ) :
    IsConnected {q : E2 | 0 ≤ surfaceH (m' + 2) (q 0) (q 1)} := by
  let m : ℕ := m' + 1
  let D : Set E2 := {q : E2 | 0 ≤ surfaceH (m' + 2) (q 0) (q 1)}
  let circ : ℝ → E2 := fun θ => vec2 (Real.cos θ) (Real.sin θ)
  have hcirc_cont : Continuous circ :=
    (contDiff_vec2 Real.contDiff_cos Real.contDiff_sin).continuous
  have hcirc_mem : ∀ θ : ℝ, circ θ ∈ D := by
    intro θ
    change 0 ≤ h2Planar (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m).re
      (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m).im
    have he := cexp_polar_pow 1 θ m
    simp only [one_mul, one_pow] at he
    rw [he, h2Planar_nonneg_iff]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one]
    have hr := Real.cos_sq_add_sin_sq ((m : ℝ) * θ)
    have hre_le : Real.cos ((m : ℝ) * θ) ≤ 1 := Real.cos_le_one _
    refine ⟨by linarith, by linarith, by nlinarith [sq_nonneg (Real.sin ((m : ℝ) * θ))]⟩
  refine ⟨⟨circ 0, hcirc_mem 0⟩, ?_⟩
  have hC_pre : IsPreconnected (Set.range circ) := isPreconnected_range hcirc_cont
  have hC_sub : Set.range circ ⊆ D := by rintro _ ⟨θ, rfl⟩; exact hcirc_mem θ
  have hpath : ∀ q ∈ D, ∃ P : Set E2, IsPreconnected P ∧ P ⊆ D ∧ q ∈ P ∧
      (Set.range circ ∩ P).Nonempty := by
    intro q hq
    let z : ℂ := e2ToCLM q
    let w : ℂ := z ^ m
    have hw_nn : 0 ≤ h2Planar w.re w.im := by
      have h : 0 ≤ surfaceH (m' + 2) (q 0) (q 1) := hq
      simpa [surfaceH, z, w] using h
    obtain ⟨hr1, hr16, hd_ge⟩ := (h2Planar_nonneg_iff w.re w.im).mp hw_nn
    have hnorm_w_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hr_ge1 : 1 ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt
      have hpow_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hlt (Nat.succ_ne_zero m')
      have hw_lt : ‖w‖ < 1 := by rw [show ‖w‖ = ‖z‖ ^ m from norm_pow z m]; exact hpow_lt
      nlinarith [norm_nonneg w]
    have hr_le4 : ‖z‖ ^ m ≤ 4 := by
      have hsq : (‖z‖ ^ m) ^ 2 ≤ 4 ^ 2 := by
        have h1 : ‖z‖ ^ m = ‖w‖ := (norm_pow z m).symm
        rw [h1]; linarith
      nlinarith [pow_nonneg (norm_nonneg z) m]
    let r : ℝ := ‖z‖
    let θ₀ : ℝ := Complex.arg z
    let k : ℤ := ⌊((m : ℝ) * θ₀) / (2 * Real.pi)⌋
    let θ₁ : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (m : ℝ)
    let γ₁ : ℝ → E2 := fun s =>
      let θ := (1 - s) * θ₀ + s * θ₁
      vec2 (r * Real.cos θ) (r * Real.sin θ)
    let γ₂ : ℝ → E2 := fun s =>
      let rad := (1 - s) * r + s * 1
      vec2 (rad * Real.cos θ₁) (rad * Real.sin θ₁)
    have hγ₁_cont : Continuous γ₁ := by
      have hθ : Continuous (fun s : ℝ => (1 - s) * θ₀ + s * θ₁) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (contDiff_vec2 contDiff_fst contDiff_snd).continuous.comp
        ((continuous_const.mul (Real.continuous_cos.comp hθ)).prodMk
          (continuous_const.mul (Real.continuous_sin.comp hθ)))
    have hγ₂_cont : Continuous γ₂ := by
      have hrad : Continuous (fun s : ℝ => (1 - s) * r + s * 1) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      exact (contDiff_vec2 contDiff_fst contDiff_snd).continuous.comp
        ((hrad.mul continuous_const).prodMk (hrad.mul continuous_const))
    have hz_polar : z = ((r * Real.cos θ₀ : ℝ) : ℂ) + ((r * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
      have h0 := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h0
      calc z = (‖z‖ : ℂ) * ((Real.cos z.arg : ℂ) + (Real.sin z.arg : ℂ) * Complex.I) := h0
        _ = ((r * Real.cos θ₀ : ℝ) : ℂ) + ((r * Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
            dsimp [r, θ₀]; push_cast; ring
    have hγ₁_0 : γ₁ 0 = q := by
      have hre := congrArg Complex.re hz_polar
      have him := congrArg Complex.im hz_polar
      simp only [z, e2ToCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
        Complex.add_im, Complex.mul_im, mul_one] at hre him
      ext i; fin_cases i
      · simp [γ₁, hre]
      · simp [γ₁, him]
    have hγ₁_1 : γ₁ 1 = γ₂ 0 := by simp [γ₁, γ₂]
    have hγ₂_1 : γ₂ 1 = circ θ₁ := by simp [γ₂, circ]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
    have hw_polar : w = ((r ^ m * Real.cos ((m : ℝ) * θ₀) : ℝ) : ℂ) +
        ((r ^ m * Real.sin ((m : ℝ) * θ₀) : ℝ) : ℂ) * Complex.I := by
      dsimp [w]; rw [hz_polar]; exact cexp_polar_pow r θ₀ m
    have hw_re : w.re = r ^ m * Real.cos ((m : ℝ) * θ₀) := by
      rw [hw_polar]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero]
      ring
    have hrm_sq : (r ^ m) ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← hnorm_w_sq]; dsimp [r, w]; rw [norm_pow]
    have hγ₁_D : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∈ D := by
      intro s hs
      let θ := (1 - s) * θ₀ + s * θ₁
      change 0 ≤ h2Planar ((((r * Real.cos θ : ℝ) : ℂ) +
          ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ m).re
        ((((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ m).im
      rw [cexp_polar_pow r θ m, h2Planar_nonneg_iff]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one]
      have hr_sq : (r ^ m * Real.cos ((m : ℝ) * θ)) ^ 2 +
          (r ^ m * Real.sin ((m : ℝ) * θ)) ^ 2 = (r ^ m) ^ 2 := by
        calc _ = (r ^ m) ^ 2 * (Real.cos ((m : ℝ) * θ) ^ 2 + Real.sin ((m : ℝ) * θ) ^ 2) := by ring
          _ = (r ^ m) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmθ : (m : ℝ) * θ = (1 - s) * ((m : ℝ) * θ₀) + s * ((2 * (k : ℝ) + 1) * Real.pi) := by
        dsimp [θ, θ₁]; field_simp
      have hcos_le : Real.cos ((m : ℝ) * θ) ≤ Real.cos ((m : ℝ) * θ₀) := by
        rw [hmθ]; exact cos_segment_to_odd_pi_le ((m : ℝ) * θ₀) s hs.1 hs.2
      have hre_le : r ^ m * Real.cos ((m : ℝ) * θ) ≤ w.re := by
        rw [hw_re]; exact mul_le_mul_of_nonneg_left hcos_le (pow_nonneg (norm_nonneg z) m)
      refine ⟨by linarith, by linarith, by nlinarith⟩
    have hγ₂_D : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∈ D := by
      intro s hs
      let rad := (1 - s) * r + s * 1
      have hrad1 : 1 ≤ rad := by dsimp [rad]; nlinarith [hs.1, hs.2]
      have hrad_r : rad ≤ r := by dsimp [rad]; nlinarith [hs.1, hs.2]
      have hradm1 : 1 ≤ rad ^ m := one_le_pow₀ hrad1
      have hradm4 : rad ^ m ≤ 4 := (pow_le_pow_left₀ (by linarith) hrad_r m).trans hr_le4
      change 0 ≤ h2Planar ((((rad * Real.cos θ₁ : ℝ) : ℂ) +
          ((rad * Real.sin θ₁ : ℝ) : ℂ) * Complex.I) ^ m).re
        ((((rad * Real.cos θ₁ : ℝ) : ℂ) + ((rad * Real.sin θ₁ : ℝ) : ℂ) * Complex.I) ^ m).im
      rw [cexp_polar_pow rad θ₁ m, h2Planar_nonneg_iff]
      have hmθ₁ : (m : ℝ) * θ₁ = Real.pi + (k : ℤ) * (2 * Real.pi) := by
        dsimp [θ₁]; field_simp; ring
      have hc : Real.cos ((m : ℝ) * θ₁) = -1 := by
        rw [hmθ₁, Real.cos_add_int_mul_two_pi, Real.cos_pi]
      have hsi : Real.sin ((m : ℝ) * θ₁) = 0 := by
        rw [hmθ₁, Real.sin_add_int_mul_two_pi, Real.sin_pi]
      rw [hc, hsi]
      simp only [mul_neg, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    let P := γ₁ '' Icc (0 : ℝ) 1 ∪ γ₂ '' Icc (0 : ℝ) 1
    have hP_pre : IsPreconnected P :=
      ((isPreconnected_Icc.image γ₁ hγ₁_cont.continuousOn).union'
        ⟨γ₁ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₁_1.symm⟩⟩
        (isPreconnected_Icc.image γ₂ hγ₂_cont.continuousOn))
    refine ⟨P, hP_pre, ?_, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₁_0⟩,
      ⟨circ θ₁, ⟨θ₁, rfl⟩, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, hγ₂_1⟩⟩⟩
    rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hγ₁_D s hs
    · exact hγ₂_D s hs
  intro U V hU hV hUV hUD hVD
  obtain ⟨qU, hqUD, hqUU⟩ := hUD
  obtain ⟨qV, hqVD, hqVV⟩ := hVD
  obtain ⟨PU, hPU_pre, hPU_sub, hqUPU, hPU_meet⟩ := hpath qU hqUD
  obtain ⟨PV, hPV_pre, hPV_sub, hqVPV, hPV_meet⟩ := hpath qV hqVD
  have htot_pre : IsPreconnected ((PU ∪ Set.range circ) ∪ PV) :=
    (hPU_pre.union' (by rwa [Set.inter_comm]) hC_pre).union'
      (let ⟨c, hc1, hc2⟩ := hPV_meet; ⟨c, Or.inr hc1, hc2⟩) hPV_pre
  have htot_sub : (PU ∪ Set.range circ) ∪ PV ⊆ U ∪ V := by
    refine Subset.trans ?_ hUV
    rintro x ((hx | hx) | hx)
    · exact hPU_sub hx
    · exact hC_sub hx
    · exact hPV_sub hx
  obtain ⟨x, hx_tot, hxU, hxV⟩ := htot_pre U V hU hV htot_sub
    ⟨qU, Or.inl (Or.inl hqUPU), hqUU⟩ ⟨qV, Or.inr hqVPV, hqVV⟩
  refine ⟨x, ?_, hxU, hxV⟩
  rcases hx_tot with ((hx | hx) | hx)
  · exact hPU_sub hx
  · exact hC_sub hx
  · exact hPV_sub hx

/-- **`GenusSurface g` is connected (`ConnectedSpace`) for EVERY `g : ℕ`!** -/
instance instConnectedSpaceGenusSurface (g : ℕ) : ConnectedSpace (GenusSurface g) := by
  rcases g with _ | _ | m'
  · exact instConnectedSpaceSphereSurface
  · exact instConnectedSpaceTorusSurface
  · let D : Set E2 := {q : E2 | 0 ≤ surfaceH (m' + 2) (q 0) (q 1)}
    have hD_conn : IsConnected D := isConnected_planarDomain m'
    let sheet (σ : ℝ) (hσ : σ ^ 2 = 1) : D → GenusSurface (m' + 2) := fun q =>
      ⟨vec3 (q.1 0) (q.1 1) (σ * Real.sqrt (surfaceH (m' + 2) (q.1 0) (q.1 1))), by
        have hnn : 0 ≤ surfaceH (m' + 2) (q.1 0) (q.1 1) := q.2
        simp only [surfacePhi, vec3_zero, vec3_one, vec3_two]
        rw [mul_pow, hσ, one_mul, Real.sq_sqrt hnn, sub_self]⟩
    have hsheet_cont : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1), Continuous (sheet σ hσ) := by
      intro σ hσ
      have hH_cont : Continuous (fun q : D => surfaceH (m' + 2) (q.1 0) (q.1 1)) := by
        have hpow : Continuous (fun z : ℂ => z ^ (m' + 1)) := continuous_id.pow (m' + 1)
        have heq : (fun q : D => surfaceH (m' + 2) (q.1 0) (q.1 1)) =
            (fun w : ℂ => h2Planar w.re w.im) ∘ (fun z : ℂ => z ^ (m' + 1)) ∘
              (e2ToCLM ∘ Subtype.val) := by
          funext q; simp [surfaceH]
        rw [heq]
        exact contDiff_h2Planar_pair.continuous.comp
          (hpow.comp (e2ToCLM.continuous.comp continuous_subtype_val))
      have hval_cont : Continuous (fun q : D => (sheet σ hσ q).1) :=
        (contDiff_vec3 contDiff_fst.fst contDiff_fst.snd contDiff_snd).continuous.comp
          ((((projCoord 0 : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).prodMk
            ((projCoord 1 : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)).prodMk
            (continuous_const.mul (Real.continuous_sqrt.comp hH_cont)))
      exact Continuous.subtype_mk hval_cont (fun q => (sheet σ hσ q).2)
    have : ConnectedSpace D := isConnected_iff_connectedSpace.mp hD_conn
    rw [connectedSpace_iff_univ]
    have huniv : (Set.univ : Set (GenusSurface (m' + 2))) =
        Set.range (sheet 1 (by norm_num)) ∪ Set.range (sheet (-1) (by norm_num)) := by
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
      have hp_eq : p.1 2 ^ 2 = surfaceH (m' + 2) (p.1 0) (p.1 1) := sub_eq_zero.mp p.2
      have hD_mem : vec2 (p.1 0) (p.1 1) ∈ D := by
        change 0 ≤ surfaceH (m' + 2) (p.1 0) (p.1 1)
        linarith [sq_nonneg (p.1 2)]
      let qD : D := ⟨vec2 (p.1 0) (p.1 1), hD_mem⟩
      have hsqrt : Real.sqrt (surfaceH (m' + 2) (p.1 0) (p.1 1)) = |p.1 2| := by
        rw [← hp_eq, Real.sqrt_sq_eq_abs]
      by_cases hp2 : 0 ≤ p.1 2
      · refine Or.inl ⟨qD, Subtype.ext ?_⟩
        ext i; fin_cases i <;> simp [sheet, qD, hsqrt, abs_of_nonneg hp2]
      · push Not at hp2
        refine Or.inr ⟨qD, Subtype.ext ?_⟩
        ext i; fin_cases i <;> simp [sheet, qD, hsqrt, abs_of_neg hp2]
    rw [huniv]
    have hq0_mem : vec2 1 0 ∈ D := by
      change 0 ≤ surfaceH (m' + 2) 1 0
      simp [surfaceH, h2Planar]
    let q0 : D := ⟨vec2 1 0, hq0_mem⟩
    refine (isConnected_range (hsheet_cont 1 (by norm_num))).union
      ⟨sheet 1 (by norm_num) q0, ⟨q0, rfl⟩, ⟨q0, ?_⟩⟩
      (isConnected_range (hsheet_cont (-1) (by norm_num)))
    apply Subtype.ext
    have hH0 : surfaceH (m' + 2) 1 0 = 0 := by simp [surfaceH, h2Planar]
    ext i; fin_cases i <;> simp [sheet, q0, hH0]

/-! ## 4. Explicit `g + 1` Pairwise-Disjoint Schottky-Double Boundary Circles -/

/-- The `j`-th `m`-th root lift of the planar circle `w(u) = (5/2 + 1/2 u₀) + i (1/2 u₁)` (`u ∈ S¹`). -/
def holeCircleLift (m j : ℕ) (u : Metric.sphere (0 : E2) 1) : E2 :=
  let a : ℝ := 5 / 2 + (1 / 2) * u.1 0
  let b : ℝ := (1 / 2) * u.1 1
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let α : ℝ := Real.arctan (b / a)
  let r : ℝ := R ^ (1 / (m : ℝ))
  let θ : ℝ := (α + 2 * Real.pi * (j : ℝ)) / (m : ℝ)
  vec2 (r * Real.cos θ) (r * Real.sin θ)

/-- Explicit `g + 1` embedded boundary circles `γ : Fin (g + 1) → S¹ → E2` covering
`{q : E2 | surfaceH g (q 0) (q 1) = 0}` for every genus `g : ℕ`. -/
def boundaryCircle : (g : ℕ) → Fin (g + 1) → Metric.sphere (0 : E2) 1 → E2
  | 0, _, u => u.1
  | 1, k, u => if (k : ℕ) = 0 then u.1 else (3 : ℝ) • u.1
  | m' + 2, k, u =>
      if (k : ℕ) = 0 then u.1
      else if (k : ℕ) = 1 then ((4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))) • u.1
      else holeCircleLift (m' + 1) ((k : ℕ) - 2) u

theorem boundaryCircle_one (k : Fin 2) :
    boundaryCircle 1 k = fun u => if (k : ℕ) = 0 then u.1 else (3 : ℝ) • u.1 := rfl

theorem boundaryCircle_add_two (m' : ℕ) (k : Fin (m' + 3)) :
    boundaryCircle (m' + 2) k = fun u =>
      if (k : ℕ) = 0 then u.1
      else if (k : ℕ) = 1 then ((4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))) • u.1
      else holeCircleLift (m' + 1) ((k : ℕ) - 2) u := rfl

lemma unit_sphere_e2_norm (u : Metric.sphere (0 : E2) 1) : ‖u.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

lemma unit_sphere_e2_sq (u : Metric.sphere (0 : E2) 1) :
    u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  rw [← norm_sq_vec2, unit_sphere_e2_norm, one_pow]

lemma holeCircleLift_pow (m j : ℕ) (hm : 1 ≤ m) (u : Metric.sphere (0 : E2) 1) :
    (e2ToCLM (holeCircleLift m j u)) ^ m =
      ((5 / 2 + (1 / 2) * u.1 0 : ℝ) : ℂ) + (((1 / 2) * u.1 1 : ℝ) : ℂ) * Complex.I := by
  have hu_sq := unit_sphere_e2_sq u
  have hu0_abs : |u.1 0| ≤ 1 := by
    have hsq : u.1 0 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (u.1 1)]
    have habs := sq_le_sq.mp hsq
    norm_num at habs
    exact habs
  let a : ℝ := 5 / 2 + (1 / 2) * u.1 0
  let b : ℝ := (1 / 2) * u.1 1
  have ha_pos : 0 < a := by dsimp [a]; linarith [(abs_le.mp hu0_abs).1]
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let α : ℝ := Real.arctan (b / a)
  let r : ℝ := R ^ (1 / (m : ℝ))
  let θ : ℝ := (α + 2 * Real.pi * (j : ℝ)) / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pow : r ^ m = R := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  have hmθ : (m : ℝ) * θ = α + (j : ℤ) * (2 * Real.pi) := by
    dsimp [θ]; push_cast; field_simp
  have h1 : e2ToCLM (holeCircleLift m j u) =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    simp [holeCircleLift, a, b, R, α, r, θ]
  have hsqrt_div : Real.sqrt (1 + (b / a) ^ 2) = R / a := by
    have : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
      have := ha_pos.ne'; field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq ha_pos.le]
  have hcos : R * Real.cos α = a := by
    dsimp [α]; rw [Real.cos_arctan, hsqrt_div]; have := ha_pos.ne'; field_simp
  have hsin : R * Real.sin α = b := by
    dsimp [α]; rw [Real.sin_arctan, hsqrt_div]; have := ha_pos.ne'; field_simp
  rw [h1, cexp_polar_pow r θ m, hr_pow, hmθ, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, hcos, hsin]

/-- **Canonical Schottky-Double Boundary Classification (`g + 1` Disjoint Embedded Circles):**
For every `g : ℕ`, the `g + 1` maps `boundaryCircle g k : S¹ → ℝ²` (`k : Fin (g + 1)`) are:
1. continuous,
2. injective,
3. pairwise disjoint across `k₁ ≠ k₂`, and
4. cover the exact planar boundary `{q : E2 | surfaceH g (q 0) (q 1) = 0}`! -/
theorem genusSurface_schottky_boundary_circles (g : ℕ) :
    (∀ k : Fin (g + 1), Continuous (boundaryCircle g k)) ∧
    (∀ k : Fin (g + 1), Function.Injective (boundaryCircle g k)) ∧
    (∀ k₁ k₂ : Fin (g + 1), k₁ ≠ k₂ →
      Disjoint (Set.range (boundaryCircle g k₁)) (Set.range (boundaryCircle g k₂))) ∧
    (⋃ k : Fin (g + 1), Set.range (boundaryCircle g k)) =
      {q : E2 | surfaceH g (q 0) (q 1) = 0} := by
  rcases g with _ | _ | m'
  · -- `g = 0`: `1` circle (`S¹`)
    refine ⟨fun _ => continuous_subtype_val, fun _ => Subtype.val_injective,
      fun k₁ k₂ hne => absurd (Fin.ext (by omega) : k₁ = k₂) hne, ?_⟩
    ext q
    simp only [Set.mem_iUnion, Set.mem_range]
    change (∃ i : Fin 1, ∃ y : Metric.sphere (0 : E2) 1, y.1 = q) ↔ 1 - (q 0 ^ 2 + q 1 ^ 2) = 0
    constructor
    · rintro ⟨_, u, rfl⟩
      have := unit_sphere_e2_sq u; linarith
    · intro hq
      have hnorm : ‖q‖ = 1 := by
        have hsq : ‖q‖ ^ 2 = 1 := by rw [norm_sq_vec2]; linarith
        nlinarith [norm_nonneg q]
      exact ⟨0, ⟨q, mem_sphere_zero_iff_norm.mpr hnorm⟩, rfl⟩
  · -- `g = 1`: `2` disjoint circles (`‖q‖ = 1` and `‖q‖ = 3`)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; rw [boundaryCircle_one]
      split_ifs
      · exact continuous_subtype_val
      · exact (continuous_const (y := (3 : ℝ))).smul continuous_subtype_val
    · intro k u₁ u₂ heq
      have heq' := heq; rw [boundaryCircle_one] at heq'; dsimp only at heq'
      split_ifs at heq'
      · exact Subtype.ext heq'
      · apply Subtype.ext
        have := congrArg ((3⁻¹ : ℝ) • ·) heq'
        simpa [smul_smul] using this
    · intro k₁ k₂ hne
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro q ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
      rw [boundaryCircle_one] at h1 h2; dsimp only at h1 h2
      fin_cases k₁ <;> fin_cases k₂
      · exact hne rfl
      · simp only [ite_true, one_ne_zero, ite_false] at h1 h2
        have hn1 : ‖q‖ = 1 := by rw [← h1]; exact unit_sphere_e2_norm u₁
        have hn2 : ‖q‖ = 3 := by
          rw [← h2, norm_smul, Real.norm_of_nonneg (by norm_num), unit_sphere_e2_norm, mul_one]
        linarith
      · simp only [ite_true, one_ne_zero, ite_false] at h1 h2
        have hn1 : ‖q‖ = 3 := by
          rw [← h1, norm_smul, Real.norm_of_nonneg (by norm_num), unit_sphere_e2_norm, mul_one]
        have hn2 : ‖q‖ = 1 := by rw [← h2]; exact unit_sphere_e2_norm u₂
        linarith
      · exact hne rfl
    · ext q
      simp only [Set.mem_iUnion, Set.mem_range]
      change (∃ i : Fin 2, ∃ y : Metric.sphere (0 : E2) 1, boundaryCircle 1 i y = q) ↔
        (9 - (q 0 ^ 2 + q 1 ^ 2)) * (q 0 ^ 2 + q 1 ^ 2 - 1) = 0
      have hq_norm : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := norm_sq_vec2 q
      constructor
      · rintro ⟨k, u, rfl⟩
        fin_cases k
        · change (9 - (u.1 0 ^ 2 + u.1 1 ^ 2)) * (u.1 0 ^ 2 + u.1 1 ^ 2 - 1) = 0
          have := unit_sphere_e2_sq u; nlinarith
        · change (9 - (((3 : ℝ) • u.1) 0 ^ 2 + ((3 : ℝ) • u.1) 1 ^ 2)) *
            (((3 : ℝ) • u.1) 0 ^ 2 + ((3 : ℝ) • u.1) 1 ^ 2 - 1) = 0
          simp only [PiLp.smul_apply, smul_eq_mul]
          have := unit_sphere_e2_sq u; nlinarith
      · intro hq
        rcases mul_eq_zero.mp hq with h9 | h1
        · have hn : ‖q‖ = 3 := by nlinarith [norm_nonneg q]
          have hu : ‖(3⁻¹ : ℝ) • q‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn]; norm_num
          refine ⟨1, ⟨(3⁻¹ : ℝ) • q, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
          simp [boundaryCircle, smul_smul]
        · have hn : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
          exact ⟨0, ⟨q, mem_sphere_zero_iff_norm.mpr hn⟩, rfl⟩
  · -- `g = m' + 2` (`m = m' + 1 ≥ 1`): `m + 2 = g + 1` disjoint circles!
    let m : ℕ := m' + 1
    have hm1 : 1 ≤ m := Nat.succ_pos m'
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlift_norm : ∀ (j : ℕ) (u : Metric.sphere (0 : E2) 1),
        (2 : ℝ) ^ 2 ≤ ‖(e2ToCLM (holeCircleLift m j u)) ^ m‖ ^ 2 ∧
          ‖(e2ToCLM (holeCircleLift m j u)) ^ m‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      intro j u
      rw [holeCircleLift_pow m j hm1 u, ← Complex.normSq_eq_norm_sq]
      have hu_sq := unit_sphere_e2_sq u
      have hu0_abs : |u.1 0| ≤ 1 := by
        have hsq : u.1 0 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (u.1 1)]
        have habs := sq_le_sq.mp hsq
        norm_num at habs
        exact habs
      obtain ⟨h1, h2⟩ := abs_le.mp hu0_abs
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one]
      constructor <;> nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. Continuity
      intro k
      rw [boundaryCircle_add_two]
      split_ifs with h0 h1
      · exact continuous_subtype_val
      · exact (continuous_const (y := (4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ)))).smul
          continuous_subtype_val
      · unfold holeCircleLift
        have hu0 : Continuous (fun u : Metric.sphere (0 : E2) 1 => u.1 0) :=
          (projCoord 0 : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
        have hu1 : Continuous (fun u : Metric.sphere (0 : E2) 1 => u.1 1) :=
          (projCoord 1 : E2 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
        have ha : Continuous (fun u : Metric.sphere (0 : E2) 1 => 5 / 2 + (1 / 2) * u.1 0) :=
          continuous_const.add (continuous_const.mul hu0)
        have hb : Continuous (fun u : Metric.sphere (0 : E2) 1 => (1 / 2) * u.1 1) :=
          continuous_const.mul hu1
        have ha_ne : ∀ u : Metric.sphere (0 : E2) 1, 5 / 2 + (1 / 2) * u.1 0 ≠ 0 := by
          intro u
          have hu_sq := unit_sphere_e2_sq u
          intro h; nlinarith [sq_nonneg (u.1 1)]
        have hR : Continuous (fun u : Metric.sphere (0 : E2) 1 =>
            Real.sqrt ((5 / 2 + (1 / 2) * u.1 0) ^ 2 + ((1 / 2) * u.1 1) ^ 2)) :=
          Real.continuous_sqrt.comp ((ha.pow 2).add (hb.pow 2))
        have hr : Continuous (fun u : Metric.sphere (0 : E2) 1 =>
            (Real.sqrt ((5 / 2 + (1 / 2) * u.1 0) ^ 2 + ((1 / 2) * u.1 1) ^ 2)) ^
              (1 / ((m' + 1 : ℕ) : ℝ))) :=
          hR.rpow_const (fun _ => Or.inr (by positivity))
        have hθ : Continuous (fun u : Metric.sphere (0 : E2) 1 =>
            (Real.arctan (((1 / 2) * u.1 1) / (5 / 2 + (1 / 2) * u.1 0)) +
              2 * Real.pi * (((k : ℕ) - 2 : ℕ) : ℝ)) / ((m' + 1 : ℕ) : ℝ)) :=
          ((Real.continuous_arctan.comp (hb.div ha ha_ne)).add continuous_const).div_const _
        exact (contDiff_vec2 contDiff_fst contDiff_snd).continuous.comp
          ((hr.mul (Real.continuous_cos.comp hθ)).prodMk
            (hr.mul (Real.continuous_sin.comp hθ)))
    · -- 2. Injectivity
      intro k u₁ u₂ heq
      rw [boundaryCircle_add_two] at heq; dsimp only at heq
      split_ifs at heq with h0 h1
      · exact Subtype.ext heq
      · apply Subtype.ext
        set c : ℝ := (4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))
        have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have := congrArg (c⁻¹ • ·) heq
        simpa [smul_smul, inv_mul_cancel₀ hc] using this
      · have hpow := congrArg (fun q => (e2ToCLM q) ^ m) heq
        rw [holeCircleLift_pow m _ hm1 u₁, holeCircleLift_pow m _ hm1 u₂] at hpow
        have hre := congrArg Complex.re hpow
        have him := congrArg Complex.im hpow
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, mul_one] at hre him
        apply Subtype.ext
        ext i; fin_cases i
        · change u₁.1 0 = u₂.1 0; linarith
        · change u₁.1 1 = u₂.1 1; linarith
    · -- 3. Pairwise disjointness across `k₁ ≠ k₂`
      intro k₁ k₂ hne
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro q ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
      have hnorm_e2 : ∀ v : E2, ‖e2ToCLM v‖ = ‖v‖ := by
        intro v
        have : ‖e2ToCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, norm_sq_vec2]
          simp [Complex.normSq_apply, sq]
        nlinarith [norm_nonneg (e2ToCLM v), norm_nonneg v]
      have hpow_norm0 : ∀ u : Metric.sphere (0 : E2) 1, ‖(e2ToCLM u.1) ^ m‖ ^ 2 = 1 := by
        intro u
        rw [norm_pow, hnorm_e2, unit_sphere_e2_norm, one_pow, one_pow]
      have hpow_norm1 : ∀ u : Metric.sphere (0 : E2) 1,
          ‖(e2ToCLM (((4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))) • u.1)) ^ m‖ ^ 2 = 16 := by
        intro u
        have hc_pos : 0 < (4 : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
        have hc_pow : ((4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))) ^ m = 4 := by
          change ((4 : ℝ) ^ (1 / (m : ℝ))) ^ m = 4
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
            one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        rw [norm_pow, hnorm_e2, norm_smul, Real.norm_of_nonneg hc_pos.le,
          unit_sphere_e2_norm, mul_one, hc_pow]
        norm_num
      rw [boundaryCircle_add_two] at h1 h2; dsimp only at h1 h2
      split_ifs at h1 with hk10 hk11
      · have hq1 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 1 := by rw [← h1]; exact hpow_norm0 u₁
        split_ifs at h2 with hk20 hk21
        · exact hne (Fin.ext (hk10.trans hk20.symm))
        · have hq2 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 16 := by rw [← h2]; exact hpow_norm1 u₂
          linarith
        · have hq2 := (hlift_norm ((k₂ : ℕ) - 2) u₂).1
          rw [h2] at hq2; linarith
      · have hq1 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 16 := by rw [← h1]; exact hpow_norm1 u₁
        split_ifs at h2 with hk20 hk21
        · have hq2 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 1 := by rw [← h2]; exact hpow_norm0 u₂
          linarith
        · exact hne (Fin.ext (hk11.trans hk21.symm))
        · have hq2 := (hlift_norm ((k₂ : ℕ) - 2) u₂).2
          rw [h2] at hq2; linarith
      · have hq_bounds := hlift_norm ((k₁ : ℕ) - 2) u₁
        rw [h1] at hq_bounds
        split_ifs at h2 with hk20 hk21
        · have hq2 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 1 := by rw [← h2]; exact hpow_norm0 u₂
          linarith
        · have hq2 : ‖(e2ToCLM q) ^ m‖ ^ 2 = 16 := by rw [← h2]; exact hpow_norm1 u₂
          linarith
        · set j₁ : ℕ := (k₁ : ℕ) - 2
          set j₂ : ℕ := (k₂ : ℕ) - 2
          have hj_ne : j₁ ≠ j₂ := by
            intro hj
            have hk1_ge : 2 ≤ (k₁ : ℕ) := by omega
            have hk2_ge : 2 ≤ (k₂ : ℕ) := by omega
            exact hne (Fin.ext (by omega))
          have hj1_lt : j₁ < m := by have := k₁.2; omega
          have hj2_lt : j₂ < m := by have := k₂.2; omega
          have hpow_eq : (e2ToCLM (holeCircleLift m j₁ u₁)) ^ m =
              (e2ToCLM (holeCircleLift m j₂ u₂)) ^ m := by rw [h1, h2]
          rw [holeCircleLift_pow m j₁ hm1 u₁, holeCircleLift_pow m j₂ hm1 u₂] at hpow_eq
          have hu_eq : u₁ = u₂ := by
            have hre := congrArg Complex.re hpow_eq
            have him := congrArg Complex.im hpow_eq
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, mul_one] at hre him
            apply Subtype.ext
            ext i; fin_cases i
            · change u₁.1 0 = u₂.1 0; linarith
            · change u₁.1 1 = u₂.1 1; linarith
          subst hu_eq
          have heq_c : e2ToCLM (holeCircleLift m j₁ u₁) =
              e2ToCLM (holeCircleLift m j₂ u₁) := by rw [h1, h2]
          let a : ℝ := 5 / 2 + (1 / 2) * u₁.1 0
          let b : ℝ := (1 / 2) * u₁.1 1
          let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
          let α : ℝ := Real.arctan (b / a)
          let r : ℝ := R ^ (1 / (m : ℝ))
          have hR_pos : 0 < R := by
            have hu_sq := unit_sphere_e2_sq u₁
            have : 0 < a ^ 2 + b ^ 2 := by dsimp [a, b]; nlinarith
            exact Real.sqrt_pos.mpr this
          have hr_ne : (r : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hR_pos _).ne'
          let θ₁ : ℝ := (α + 2 * Real.pi * (j₁ : ℝ)) / (m : ℝ)
          let θ₂ : ℝ := (α + 2 * Real.pi * (j₂ : ℝ)) / (m : ℝ)
          have hc1 : e2ToCLM (holeCircleLift m j₁ u₁) =
              (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [holeCircleLift, e2ToCLM_apply, vec2_zero, vec2_one]
            dsimp [a, b, R, α, r, θ₁]; push_cast; ring
          have hc2 : e2ToCLM (holeCircleLift m j₂ u₁) =
              (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [holeCircleLift, e2ToCLM_apply, vec2_zero, vec2_one]
            dsimp [a, b, R, α, r, θ₂]; push_cast; ring
          rw [hc1, hc2] at heq_c
          have hexp_eq : Complex.exp ((θ₁ : ℂ) * Complex.I) =
              Complex.exp ((θ₂ : ℂ) * Complex.I) := mul_left_cancel₀ hr_ne heq_c
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
          obtain ⟨nInt, hnInt⟩ := hexp_eq
          have him_eq := congrArg Complex.im hnInt
          simp at him_eq
          have hdiff : θ₁ - θ₂ = 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) / (m : ℝ) := by
            dsimp [θ₁, θ₂]; ring
          have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
          have hjm : (j₁ : ℝ) - (j₂ : ℝ) = (nInt : ℝ) * (m : ℝ) := by
            have h1' : θ₁ - θ₂ = (nInt : ℝ) * (2 * Real.pi) := by linarith
            rw [hdiff] at h1'
            have h2' : 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) =
                (nInt : ℝ) * (2 * Real.pi) * (m : ℝ) :=
              (div_eq_iff hm_pos.ne').mp h1'
            have h3' : 2 * Real.pi * ((j₁ : ℝ) - (j₂ : ℝ)) =
                2 * Real.pi * ((nInt : ℝ) * (m : ℝ)) := by linarith
            exact mul_left_cancel₀ hpi_ne h3'
          have hjm_int : (j₁ : ℤ) - (j₂ : ℤ) = nInt * (m : ℤ) := by
            exact_mod_cast hjm
          have hn0 : nInt = 0 := by
            by_contra hnz
            rcases lt_or_gt_of_ne hnz with hneg | hpos
            · have : nInt * (m : ℤ) ≤ (-1) * (m : ℤ) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            · have : 1 * (m : ℤ) ≤ nInt * (m : ℤ) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
          rw [hn0, zero_mul] at hjm_int
          exact hj_ne (by omega)
    · -- 4. Exact coverage of `{q : E2 | surfaceH (m' + 2) (q 0) (q 1) = 0}`
      ext q
      simp only [Set.mem_iUnion, Set.mem_range]
      change (∃ i : Fin (m' + 3), ∃ y : Metric.sphere (0 : E2) 1, boundaryCircle (m' + 2) i y = q) ↔
        h2Planar (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ m).re
          (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ m).im = 0
      simp only [← e2ToCLM_apply]
      have hq_norm_sq : ∀ v : E2, ‖e2ToCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
        intro v
        rw [← Complex.normSq_eq_norm_sq, norm_sq_vec2]
        simp [Complex.normSq_apply, sq]
      constructor
      · rintro ⟨k, u, rfl⟩
        rw [boundaryCircle_add_two]; dsimp only
        split_ifs with hk0 hk1
        · rw [h2Planar_eq_zero_iff]
          left
          have hu := unit_sphere_e2_norm u
          have h1 : ‖(e2ToCLM u.1) ^ m‖ ^ 2 = 1 := by
            rw [norm_pow]
            have : ‖e2ToCLM u.1‖ = 1 := by
              nlinarith [hq_norm_sq u.1, norm_nonneg (e2ToCLM u.1)]
            rw [this, one_pow, one_pow]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
          simpa [sq] using h1
        · rw [h2Planar_eq_zero_iff]
          right; left
          let c : ℝ := (4 : ℝ) ^ (1 / ((m' + 1 : ℕ) : ℝ))
          have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
          have hc_pow : c ^ m = 4 := by
            change ((4 : ℝ) ^ (1 / (m : ℝ))) ^ m = 4
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
              one_div_mul_cancel hm_pos.ne', Real.rpow_one]
          have h1 : ‖(e2ToCLM (c • u.1)) ^ m‖ ^ 2 = 16 := by
            rw [norm_pow, map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
            have : ‖e2ToCLM u.1‖ = 1 := by
              nlinarith [hq_norm_sq u.1, unit_sphere_e2_norm u, norm_nonneg (e2ToCLM u.1)]
            rw [this, mul_one, hc_pow]
            norm_num
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
          simpa [c, sq] using h1
        · rw [h2Planar_eq_zero_iff]
          right; right
          have hpow := holeCircleLift_pow m ((k : ℕ) - 2) hm1 u
          rw [hpow]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one]
          have := unit_sphere_e2_sq u
          linarith
      · intro hq0
        let z : ℂ := e2ToCLM q
        let w : ℂ := z ^ m
        rcases (h2Planar_eq_zero_iff w.re w.im).mp hq0 with hr1 | hr16 | hd
        · have hw1 : ‖w‖ = 1 := by
            have : ‖w‖ ^ 2 = 1 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
            nlinarith [norm_nonneg w]
          have hq1 : ‖q‖ = 1 := by
            have hz1 : ‖z‖ = 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := pow_lt_one₀ (norm_nonneg z) hlt (Nat.succ_ne_zero m')
                rw [← norm_pow] at this; linarith
              · have : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt (Nat.succ_ne_zero m')
                rw [← norm_pow] at this; linarith
            nlinarith [hq_norm_sq q, norm_nonneg q]
          exact ⟨0, ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, rfl⟩
        · have hw4 : ‖w‖ = 4 := by
            have : ‖w‖ ^ 2 = 4 ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
            nlinarith [norm_nonneg w]
          let c : ℝ := (4 : ℝ) ^ (1 / (m : ℝ))
          have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
          have hc_pow : c ^ m = 4 := by
            dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              one_div_mul_cancel hm_pos.ne', Real.rpow_one]
          have hqc : ‖q‖ = c := by
            have hzc : ‖z‖ = c := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := pow_lt_pow_left₀ hlt (norm_nonneg z) (Nat.succ_ne_zero m')
                rw [← norm_pow, hc_pow] at this; linarith
              · have := pow_lt_pow_left₀ hgt hc_pos.le (Nat.succ_ne_zero m')
                rw [← norm_pow, hc_pow] at this; linarith
            nlinarith [hq_norm_sq q, norm_nonneg q]
          have hu : ‖c⁻¹ • q‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hqc,
              inv_mul_cancel₀ hc_pos.ne']
          refine ⟨⟨1, by omega⟩, ⟨c⁻¹ • q, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
          rw [boundaryCircle_add_two]
          change (if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then c • (c⁻¹ • q) else _) = q
          simp only [one_ne_zero, ite_false, ite_true, smul_smul,
            mul_inv_cancel₀ hc_pos.ne', one_smul]
        · let u_vec : E2 := vec2 (2 * (w.re - 5 / 2)) (2 * w.im)
          have hu_norm : ‖u_vec‖ = 1 := by
            have : ‖u_vec‖ ^ 2 = 1 := by
              rw [norm_sq_vec2]; simp [u_vec]; linarith
            nlinarith [norm_nonneg u_vec]
          let u : Metric.sphere (0 : E2) 1 := ⟨u_vec, mem_sphere_zero_iff_norm.mpr hu_norm⟩
          have hz0_pow : (e2ToCLM (holeCircleLift m 0 u)) ^ m = w := by
            rw [holeCircleLift_pow m 0 hm1 u]
            apply Complex.ext <;> simp [u, u_vec]
          have hw_ne : w ≠ 0 := by
            obtain ⟨hb1, _⟩ := hole_inside_annulus hd.le
            intro h; rw [h] at hb1; norm_num at hb1
          let z₀ : ℂ := e2ToCLM (holeCircleLift m 0 u)
          have hz0_ne : z₀ ≠ 0 := by
            intro h; apply hw_ne; rw [← hz0_pow]; dsimp [z₀] at h; rw [h, zero_pow (Nat.ne_of_gt hm1)]
          let ζ : ℂ := z / z₀
          have hζ_pow : ζ ^ m = 1 := by
            dsimp [ζ, z₀]; rw [div_pow, hz0_pow]; exact div_self hw_ne
          have hζ_norm : ‖ζ‖ = 1 := by
            have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ_pow, norm_one]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · linarith [pow_lt_one₀ (norm_nonneg ζ) hlt (Nat.ne_of_gt hm1)]
            · linarith [one_lt_pow₀ hgt (Nat.ne_of_gt hm1)]
          have hζ_exp : ζ = Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) := by
            have := Complex.norm_mul_exp_arg_mul_I ζ
            rw [hζ_norm, Complex.ofReal_one, one_mul] at this
            exact this.symm
          have hexp1 : Complex.exp (((m : ℂ) * (Complex.arg ζ : ℂ)) * Complex.I) = 1 := by
            rw [mul_assoc, Complex.exp_nat_mul, ← hζ_exp, hζ_pow]
          rw [Complex.exp_eq_one_iff] at hexp1
          obtain ⟨kInt, hkInt⟩ := hexp1
          have him_k := congrArg Complex.im hkInt
          simp at him_k
          have harg_eq : Complex.arg ζ = 2 * Real.pi * (kInt : ℝ) / (m : ℝ) := by
            rw [eq_div_iff hm_pos.ne']; linarith
          let jInt : ℤ := kInt % (m : ℤ)
          have hj_nn : 0 ≤ jInt := Int.emod_nonneg kInt (by omega)
          have hj_lt_z : jInt < (m : ℤ) := Int.emod_lt_of_pos kInt (by omega)
          let j : ℕ := jInt.toNat
          have hj_cast : (j : ℤ) = jInt := Int.toNat_of_nonneg hj_nn
          have hj_lt : j < m := by omega
          have hζ_j : ζ = Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [hζ_exp, harg_eq]
            apply Complex.exp_eq_exp_iff_exists_int.mpr
            refine ⟨kInt / (m : ℤ), ?_⟩
            have hdiv : kInt = (m : ℤ) * (kInt / (m : ℤ)) + (j : ℤ) := by
              rw [hj_cast, Int.mul_ediv_add_emod]
            have hdiv_r : (kInt : ℝ) = (m : ℝ) * ((kInt / (m : ℤ) : ℤ) : ℝ) + (j : ℝ) := by
              exact_mod_cast hdiv
            have hreal_eq : 2 * Real.pi * (kInt : ℝ) / (m : ℝ) =
                2 * Real.pi * (j : ℝ) / (m : ℝ) + ((kInt / (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
              rw [hdiv_r]; have := hm_pos.ne'; field_simp; ring
            rw [hreal_eq]; push_cast; ring
          have hlift_j : e2ToCLM (holeCircleLift m j u) = z₀ * ζ := by
            let a : ℝ := 5 / 2 + (1 / 2) * u.1 0
            let b : ℝ := (1 / 2) * u.1 1
            let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
            let α : ℝ := Real.arctan (b / a)
            let r : ℝ := R ^ (1 / (m : ℝ))
            have h1 : z₀ = (r : ℂ) * Complex.exp (((α / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp only [z₀, holeCircleLift, e2ToCLM_apply, vec2_zero, vec2_one]
              dsimp [a, b, R, α, r]; simp; ring
            have h2 : e2ToCLM (holeCircleLift m j u) =
                (r : ℂ) * Complex.exp ((((α + 2 * Real.pi * (j : ℝ)) / (m : ℝ) : ℝ) : ℂ) *
                  Complex.I) := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp only [holeCircleLift, e2ToCLM_apply, vec2_zero, vec2_one]
              dsimp [a, b, R, α, r]; push_cast; ring
            calc e2ToCLM (holeCircleLift m j u)
                = (r : ℂ) * Complex.exp ((((α + 2 * Real.pi * (j : ℝ)) / (m : ℝ) : ℝ) : ℂ) *
                    Complex.I) := h2
              _ = (r : ℂ) * (Complex.exp (((α / (m : ℝ) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)) := by
                  rw [← Complex.exp_add]; congr 2; push_cast; ring
              _ = z₀ * ζ := by rw [← mul_assoc, ← h1, ← hζ_j]
          have hzeq : e2ToCLM (holeCircleLift m j u) = z := by
            rw [hlift_j]; dsimp [ζ]; exact mul_div_cancel₀ z hz0_ne
          have hq_eq : holeCircleLift m j u = q := by
            have hre := congrArg Complex.re hzeq
            have him := congrArg Complex.im hzeq
            simp only [z, e2ToCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
              zero_add, Complex.add_im, Complex.mul_im, mul_one] at hre him
            ext i; fin_cases i
            · exact hre
            · exact him
          refine ⟨⟨j + 2, by omega⟩, u, ?_⟩
          rw [boundaryCircle_add_two]; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
            and_false, ite_false, Nat.reduceEqDiff, Nat.add_sub_cancel]
          exact hq_eq

/-! ## 5. `(g - 1)`-Sheeted Smooth Unbranched Covering `coverMap g : GenusSurface g → GenusSurface 2` -/

/-- Ambient `(g - 1)`-fold polynomial branched-at-origin map `(x, y, t) ↦ (Re(z^m), Im(z^m), t)`. -/
def coverAmb (m : ℕ) (p : E3) : E3 :=
  let w : ℂ := (e3ToCLM p) ^ m
  vec3 w.re w.im (p 2)

theorem contDiff_coverAmb (m : ℕ) : ContDiff ℝ ∞ (coverAmb m) := by
  have hpow : ContDiff ℝ ∞ (fun p : E3 => (e3ToCLM p) ^ m) :=
    (((contDiff_id (𝕜 := ℂ)).pow m).restrict_scalars ℝ).comp e3ToCLM.contDiff
  exact contDiff_vec3 (Complex.reCLM.contDiff.comp hpow)
    (Complex.imCLM.contDiff.comp hpow) (projCoord 2).contDiff

theorem surfacePhi_coverAmb (g : ℕ) (hg : 2 ≤ g) (p : E3) :
    surfacePhi 2 (coverAmb (g - 1) p) = surfacePhi g p := by
  obtain ⟨m', rfl⟩ : ∃ m', g = m' + 2 := ⟨g - 2, by omega⟩
  simp [surfacePhi, surfaceH, coverAmb]

/-- The `(g - 1)`-sheeted smooth unbranched covering `π_{g-1} : GenusSurface g → GenusSurface 2`
for every `g ≥ 2`. -/
def coverMap (g : ℕ) (hg : 2 ≤ g) (p : GenusSurface g) : GenusSurface 2 :=
  ⟨coverAmb (g - 1) p.1, by rw [surfacePhi_coverAmb g hg, p.2]⟩

theorem coverAmb_fderiv_injective (g : ℕ) (hg : 2 ≤ g) (p : GenusSurface g) :
    Function.Injective (fderiv ℝ (coverAmb (g - 1)) p.1) := by
  obtain ⟨m', rfl⟩ : ∃ m', g = m' + 2 := ⟨g - 2, by omega⟩
  let m : ℕ := m' + 1
  let z : ℂ := e3ToCLM p.1
  let w : ℂ := z ^ m
  have hw_nn : 0 ≤ h2Planar w.re w.im := by
    have h := p.2
    rw [surfacePhi_add_two] at h
    have : p.1 2 ^ 2 = h2Planar w.re w.im := sub_eq_zero.mp h
    linarith [sq_nonneg (p.1 2)]
  have hw_ne : w ≠ 0 := by
    have hr1 := ((h2Planar_nonneg_iff w.re w.im).mp hw_nn).1
    intro h; rw [h] at hr1; norm_num at hr1
  have hz_ne : z ≠ 0 := by
    intro h; apply hw_ne; dsimp [w, m]; rw [h, zero_pow (Nat.succ_ne_zero m')]
  have hderiv_ne : (m : ℂ) * z ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')) (pow_ne_zero _ hz_ne)
  have hpow_d : HasFDerivAt (𝕜 := ℝ) ((fun u : ℂ => u ^ m) ∘ e3ToCLM)
      ((mulComplexCLM ((m : ℂ) * z ^ (m - 1))).comp e3ToCLM) p.1 :=
    (hasFDerivAt_cpow_real m z).comp p.1 e3ToCLM.hasFDerivAt
  have heq_amb : coverAmb m = fun q : E3 =>
      Complex.reCLM (((fun u : ℂ => u ^ m) ∘ e3ToCLM) q) • (eCoord 0 : E3) +
      Complex.imCLM (((fun u : ℂ => u ^ m) ∘ e3ToCLM) q) • (eCoord 1 : E3) +
      (projCoord 2 q) • (eCoord 2 : E3) := by
    ext q i; fin_cases i <;> simp [coverAmb, vec3, eCoord, projCoord]
  have hd_amb : HasFDerivAt (coverAmb m)
      ((Complex.reCLM.comp
          ((mulComplexCLM ((m : ℂ) * z ^ (m - 1))).comp e3ToCLM)).smulRight (eCoord 0) +
       (Complex.imCLM.comp
          ((mulComplexCLM ((m : ℂ) * z ^ (m - 1))).comp e3ToCLM)).smulRight (eCoord 1) +
       (projCoord 2 : E3 →L[ℝ] ℝ).smulRight (eCoord 2)) p.1 := by
    rw [heq_amb]
    exact (((Complex.reCLM.hasFDerivAt.comp p.1 hpow_d).smul_const (eCoord 0)).add
      ((Complex.imCLM.hasFDerivAt.comp p.1 hpow_d).smul_const (eCoord 1))).add
      ((projCoord 2 : E3 →L[ℝ] ℝ).hasFDerivAt.smul_const (eCoord 2))
  change Function.Injective (fderiv ℝ (coverAmb m) p.1)
  rw [hd_amb.fderiv, injective_iff_map_eq_zero]
  intro v hv
  have hv0 := congrArg (fun u : E3 => u 0) hv
  have hv1 := congrArg (fun u : E3 => u 1) hv
  have hv2 := congrArg (fun u : E3 => u 2) hv
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    mulComplexCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, eCoord, projCoord, PiLp.proj_apply]
    at hv0 hv1 hv2
  have he00 : (EuclideanSpace.single 0 (1 : ℝ) : E3) 0 = 1 := rfl
  have he10 : (EuclideanSpace.single 1 (1 : ℝ) : E3) 0 = 0 := rfl
  have he20 : (EuclideanSpace.single 2 (1 : ℝ) : E3) 0 = 0 := rfl
  have he01 : (EuclideanSpace.single 0 (1 : ℝ) : E3) 1 = 0 := rfl
  have he11 : (EuclideanSpace.single 1 (1 : ℝ) : E3) 1 = 1 := rfl
  have he21 : (EuclideanSpace.single 2 (1 : ℝ) : E3) 1 = 0 := rfl
  have he02 : (EuclideanSpace.single 0 (1 : ℝ) : E3) 2 = 0 := rfl
  have he12 : (EuclideanSpace.single 1 (1 : ℝ) : E3) 2 = 0 := rfl
  have he22 : (EuclideanSpace.single 2 (1 : ℝ) : E3) 2 = 1 := rfl
  rw [he00, he10, he20] at hv0
  rw [he01, he11, he21] at hv1
  rw [he02, he12, he22] at hv2
  have hc_zero : ((m : ℂ) * z ^ (m - 1)) * e3ToCLM v = 0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; linarith
  have he3_zero : e3ToCLM v = 0 := (mul_eq_zero.mp hc_zero).resolve_left hderiv_ne
  ext i; fin_cases i
  · simpa using congrArg Complex.re he3_zero
  · simpa using congrArg Complex.im he3_zero
  · change v 2 = 0; linarith

/-- **`coverMap g` is `ContMDiff` and a chartwise local diffeomorphism at every point!** -/
theorem coverMap_smooth_and_localDiffeo (g : ℕ) (hg : 2 ≤ g) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (coverMap g hg) ∧
      ∀ p : GenusSurface g,
        Function.Injective
          (fderiv ℝ (mChart 2 (coverMap g hg p) ∘ coverMap g hg ∘ (mChart 2 p).symm)
            (mChart 2 p p)) :=
  regularSurface_localDiffeo_of_ambient (contDiff_coverAmb (g - 1))
    (surfacePhi_coverAmb g hg) (coverAmb_fderiv_injective g hg)

/-- Exact `(g - 1)`-element fiber equivalence `Fin (g - 1) ≃ {p : GenusSurface g // coverMap g p = q}`
over every `q : GenusSurface 2` (`g ≥ 2`). -/
theorem coverMap_fiber_card_and_surjective (g : ℕ) (hg : 2 ≤ g) :
    Function.Surjective (coverMap g hg) ∧
      ∀ q : GenusSurface 2, Nat.card {p : GenusSurface g // coverMap g hg p = q} = g - 1 := by
  have hcard : ∀ q : GenusSurface 2,
      Nonempty (Fin (g - 1) ≃ {p : GenusSurface g // coverMap g hg p = q}) := by
    intro q
    set m : ℕ := g - 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    set w : ℂ := e3ToCLM q.1
    have hw_nn : 0 ≤ h2Planar w.re w.im := by
      have h := q.2; rw [surfacePhi_two] at h
      have : q.1 2 ^ 2 = h2Planar w.re w.im := by simpa [w] using sub_eq_zero.mp h
      linarith [sq_nonneg (q.1 2)]
    have hw_norm_pos : 0 < ‖w‖ := by
      have hr1 := ((h2Planar_nonneg_iff w.re w.im).mp hw_nn).1
      have : 1 ≤ ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
      nlinarith [norm_nonneg w]
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_norm_pos
    set r : ℝ := ‖w‖ ^ (1 / (m : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hw_norm_pos _
    have hr_pow : r ^ m = ‖w‖ := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw_norm_pos.le,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    let zRoot (j : Fin m) : ℂ :=
      (r : ℂ) * Complex.exp ((((Complex.arg w + 2 * Real.pi * (j : ℕ)) / (m : ℝ) : ℝ) : ℂ) *
        Complex.I)
    have hzRoot_pow : ∀ j : Fin m, (zRoot j) ^ m = w := by
      intro j
      dsimp [zRoot]
      rw [mul_pow, ← Complex.ofReal_pow, hr_pow, ← Complex.exp_nat_mul]
      have hmθ_r : (m : ℝ) * ((Complex.arg w + 2 * Real.pi * (j : ℕ)) / (m : ℝ)) =
          Complex.arg w + ((j : ℕ) : ℤ) * (2 * Real.pi) := by
        have := hm_pos.ne'; push_cast; field_simp
      have hmθ : (m : ℂ) * ((((Complex.arg w + 2 * Real.pi * (j : ℕ)) / (m : ℝ) : ℝ) : ℂ) *
          Complex.I) =
          ((Complex.arg w + ((j : ℕ) : ℤ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hmθ_r]
      rw [hmθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      exact Complex.norm_mul_exp_arg_mul_I w
    let mkFib (j : Fin m) : {p : GenusSurface g // coverMap g hg p = q} :=
      ⟨⟨vec3 (zRoot j).re (zRoot j).im (q.1 2), by
          rw [← surfacePhi_coverAmb g hg]
          have hc : coverAmb m (vec3 (zRoot j).re (zRoot j).im (q.1 2)) = q.1 := by
            have he : e3ToCLM (vec3 (zRoot j).re (zRoot j).im (q.1 2)) = zRoot j := by
              simp [Complex.re_add_im]
            ext i; fin_cases i
            · simp [coverAmb, he, hzRoot_pow, w]
            · simp [coverAmb, he, hzRoot_pow, w]
            · simp [coverAmb]
          rw [hc]; exact q.2⟩, by
        apply Subtype.ext
        have he : e3ToCLM (vec3 (zRoot j).re (zRoot j).im (q.1 2)) = zRoot j := by
          simp [Complex.re_add_im]
        ext i; fin_cases i <;> simp [coverMap, coverAmb, m, he, hzRoot_pow, w]⟩
    refine ⟨Equiv.ofBijective mkFib ⟨?_, ?_⟩⟩
    · -- Injectivity of `mkFib`
      intro j₁ j₂ h_eq
      have hv := congrArg (fun x => x.1.1) h_eq
      have hre := congrArg (fun v : E3 => v 0) hv
      have him := congrArg (fun v : E3 => v 1) hv
      simp only [mkFib, vec3_zero, vec3_one] at hre him
      have hzc : zRoot j₁ = zRoot j₂ := Complex.ext hre him
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hexp := mul_left_cancel₀ hr_ne hzc
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨nInt, hnInt⟩ := hexp
      have him_eq := congrArg Complex.im hnInt
      simp at him_eq
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hjm : ((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ) = (nInt : ℝ) * (m : ℝ) := by
        have h1 : (Complex.arg w + 2 * Real.pi * (j₁ : ℕ)) / (m : ℝ) -
            (Complex.arg w + 2 * Real.pi * (j₂ : ℕ)) / (m : ℝ) =
            (nInt : ℝ) * (2 * Real.pi) := by linarith
        have h2 : 2 * Real.pi * (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) / (m : ℝ) =
            (nInt : ℝ) * (2 * Real.pi) := by linarith [show
              (Complex.arg w + 2 * Real.pi * (j₁ : ℕ)) / (m : ℝ) -
              (Complex.arg w + 2 * Real.pi * (j₂ : ℕ)) / (m : ℝ) =
              2 * Real.pi * (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) / (m : ℝ) by ring]
        have h3 : 2 * Real.pi * (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) =
            2 * Real.pi * ((nInt : ℝ) * (m : ℝ)) := by
          have := (div_eq_iff hm_pos.ne').mp h2; linarith
        exact mul_left_cancel₀ hpi_ne h3
      have hjm_int : ((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ) = nInt * (m : ℤ) := by
        exact_mod_cast hjm
      have hn0 : nInt = 0 := by
        have := j₁.2; have := j₂.2
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · have : nInt * (m : ℤ) ≤ (-1) * (m : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · have : 1 * (m : ℤ) ≤ nInt * (m : ℤ) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      rw [hn0, zero_mul] at hjm_int
      exact Fin.ext (by omega)
    · -- Surjectivity of `mkFib`
      rintro ⟨p, hp⟩
      have hp_amb : coverAmb m p.1 = q.1 := congrArg Subtype.val hp
      let z : ℂ := e3ToCLM p.1
      have hzm : z ^ m = w := by
        have h0 := congrArg (fun v : E3 => v 0) hp_amb
        have h1 := congrArg (fun v : E3 => v 1) hp_amb
        apply Complex.ext
        · simpa [coverAmb, z, w] using h0
        · simpa [coverAmb, z, w] using h1
      have hp2 : p.1 2 = q.1 2 := by
        have h2 := congrArg (fun v : E3 => v 2) hp_amb
        simpa [coverAmb] using h2
      let j0 : Fin m := ⟨0, by omega⟩
      have hm_ne0 : m ≠ 0 := Nat.ne_of_gt hm1
      have hz0_ne : zRoot j0 ≠ 0 := by
        intro h; apply hw_ne; rw [← hzRoot_pow j0, h, zero_pow hm_ne0]
      let ζ : ℂ := z / zRoot j0
      have hζ_pow : ζ ^ m = 1 := by
        dsimp [ζ]; rw [div_pow, hzm, hzRoot_pow j0]; exact div_self hw_ne
      have hζ_norm : ‖ζ‖ = 1 := by
        have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ_pow, norm_one]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [pow_lt_one₀ (norm_nonneg ζ) hlt hm_ne0]
        · linarith [one_lt_pow₀ hgt hm_ne0]
      have hζ_exp : ζ = Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I ζ
        rw [hζ_norm, Complex.ofReal_one, one_mul] at this
        exact this.symm
      have hexp1 : Complex.exp (((m : ℂ) * (Complex.arg ζ : ℂ)) * Complex.I) = 1 := by
        rw [mul_assoc, Complex.exp_nat_mul, ← hζ_exp, hζ_pow]
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨kInt, hkInt⟩ := hexp1
      have him_k := congrArg Complex.im hkInt
      simp at him_k
      have harg_eq : Complex.arg ζ = 2 * Real.pi * (kInt : ℝ) / (m : ℝ) := by
        rw [eq_div_iff hm_pos.ne']; linarith
      let jInt : ℤ := kInt % (m : ℤ)
      have hj_nn : 0 ≤ jInt := Int.emod_nonneg kInt (by omega)
      have hj_lt_z : jInt < (m : ℤ) := Int.emod_lt_of_pos kInt (by omega)
      let j : Fin m := ⟨jInt.toNat, by omega⟩
      have hj_cast : ((j : ℕ) : ℤ) = jInt := Int.toNat_of_nonneg hj_nn
      have hζ_j : ζ = Complex.exp (((2 * Real.pi * (j : ℕ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hζ_exp, harg_eq]
        apply Complex.exp_eq_exp_iff_exists_int.mpr
        refine ⟨kInt / (m : ℤ), ?_⟩
        have hdiv : kInt = (m : ℤ) * (kInt / (m : ℤ)) + ((j : ℕ) : ℤ) := by
          rw [hj_cast, Int.mul_ediv_add_emod]
        have hdiv_r : (kInt : ℝ) = (m : ℝ) * ((kInt / (m : ℤ) : ℤ) : ℝ) + (j : ℕ) := by
          exact_mod_cast hdiv
        have hreal_eq : 2 * Real.pi * (kInt : ℝ) / (m : ℝ) =
            2 * Real.pi * (j : ℕ) / (m : ℝ) + ((kInt / (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hdiv_r]; have := hm_pos.ne'; field_simp; ring
        rw [hreal_eq]; push_cast; ring
      have hroot_eq : zRoot j = z := by
        have hprod : zRoot j0 * ζ = z := mul_div_cancel₀ z hz0_ne
        calc zRoot j
            = (r : ℂ) * Complex.exp ((((Complex.arg w + 2 * Real.pi * (j : ℕ)) / (m : ℝ) : ℝ) : ℂ) *
                Complex.I) := rfl
          _ = (r : ℂ) * (Complex.exp ((((Complex.arg w + 2 * Real.pi * (0 : ℕ)) / (m : ℝ) : ℝ) : ℂ) *
                Complex.I) *
              Complex.exp (((2 * Real.pi * (j : ℕ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
          _ = zRoot j0 * ζ := by rw [← mul_assoc, ← hζ_j]
          _ = z := hprod
      refine ⟨j, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      ext i; fin_cases i
      · simp [mkFib, hroot_eq, z]
      · simp [mkFib, hroot_eq, z]
      · simp [mkFib, hp2]
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain ⟨e⟩ := hcard q
    have j0 : Fin (g - 1) := ⟨0, by omega⟩
    exact ⟨(e j0).1, (e j0).2⟩
  · obtain ⟨e⟩ := hcard q
    rw [← Nat.card_congr e, Nat.card_fin]

/-- **Unconditional Higher-Genus (`g ≥ 2`) Unbranched Covering Pullback Theorem:**
For every integer `g ≥ 2` and **any** smooth Lagrangian self-shrinker immersion
`F₂ : GenusSurface 2 → Amb 2` with constant `c`, the `(g - 1)`-sheeted unbranched covering pullback
`F₂ ∘ coverMap g hg : GenusSurface g → Amb 2` is unconditionally a smooth Lagrangian self-shrinker
immersion with the exact same constant `c` on `GenusSurface g`! -/
theorem genusSurface_unbranched_cover_pullback (g : ℕ) (hg : 2 ≤ g)
    {F₂ : GenusSurface 2 → Amb 2} {c : ℝ}
    (hLag₂ : IsLagImmersionManifold 2 (JAmb 2) F₂)
    (hShr₂ : IsShrinkerManifold 2 (JAmb 2) F₂ c) :
    IsLagImmersionManifold 2 (JAmb 2) (F₂ ∘ coverMap g hg) ∧
      IsShrinkerManifold 2 (JAmb 2) (F₂ ∘ coverMap g hg) c :=
  isLagImmersion_and_isShrinker_comp_localDiffeo hLag₂ hShr₂
    (coverMap_smooth_and_localDiffeo g hg).1
    (coverMap_smooth_and_localDiffeo g hg).2

end HigherGenusShrinkers
