import HigherGenusShrinkers.WhitneyAndProducts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dual-Chirality Special-Lagrangian Catenoids, Generating-Function Gluing, & Origin Neck-Pinching Barriers

Formalizes Section 5 of the white paper:
1. **Theorem 5.1 (`dual_chirality_special_lagrangian_catenoid`):** In complex dimension `2`, both
   opposite-chirality catenoids `N_ε^(σ)(r, τ) = (r + i σ ε² / r) (cos τ, sin τ)` (`σ ∈ {+1, -1}`,
   i.e., `σ² = 1`) are exact (`ω₀ = 0`, waist Liouville period `0`), special Lagrangian with
   strictly real positive complex volume determinant `det_ℂ(∂_r N_ε, ∂_τ N_ε) = r + ε⁴ / r³ > 0`
   (`θ ≡ 0`, `H ≡ 0`), and carry opposite radial Legendrian primitives `φ^(σ)(r) = -2 σ ε² log(r / ε)`.
2. **Theorem 5.2 (`generating_function_gluing_and_period_obstruction`):** Exact Cartan–Liouville
   generating-function identity `(x · ∇h - 2h)'(r) = r h''(r) - h'(r)` for radial graphical collars
   `F(x) = x + i ∇h(x)`, exact boundary jump `φ(1) - φ(ε) = -σ ε² (1 + 2 log(1/ε))` for any smooth
   cutoff connecting `h(r) = σ ε² log r` at `r = ε` to `h(1) = h'(1) = 0` at `r = 1`, and the
   multi-neck handle Liouville period formula across `g ≥ 2` handles.
3. **Theorem 5.3 (`origin_crossing_neck_pinching_barriers`):** Formalizes the two analytical
   neck-pinching barriers at unrotated origin crossings:
   - *Barrier 1 (Anisotropic-Scale Eigenfunction Cancellation):* Solving `L_shr(u₁) = +12(φ₁ - φ₂)`
     via `L_shr(φ₁ - φ₂) = -24(φ₁ - φ₂)` forces `u₁ = -(1/2)(φ₁ - φ₂)`, whose induced height shift
     `2 u₁(p₀⁺) = -1` cancels the scaling height jump `+1` (`1 + 2 u₁(p₀⁺) = 0`).
   - *Barrier 2 (Logarithmic Green's-Function Neck Pinching):* Proves the exact pointwise normal
     projection identity `(∂_{ε²} N_ε^(σ))(r, τ)^⊥ = σ · J dN_ε^(σ)(∇_g log r)` for all `r, ε > 0`,
     and shows that canceling the constant exterior defect `+6 ε² (1 + 2 log(1/ε))` via `-12 a₀`
     forces `a₀ = (1/2) ε² (1 + 2 log(1/ε))`, whose collar logarithmic slope
     `a₀ / log(1/ε) = ε² + ε² / (2 log(1/ε))` drives `-J dN_ε^(+1)(∇_g(ε² log r)) = -(∂_{ε²} N_ε^(+1))^⊥`,
     annihilating the leading neck parameter `ε² - ε² = 0`.
-/

noncomputable section

open Real

namespace HigherGenusShrinkers

/-- Dual-chirality catenoid neck `N_ε^(σ)(r, τ) = (r + i σ ε² / r) (cos τ, sin τ)` in `ℂ²`. -/
def catenoidNeck (σ ε r τ : ℝ) : Fin 2 → ℂ :=
  let z : ℂ := (r : ℂ) + Complex.I * (σ * ε ^ 2 / r : ℝ)
  ![z * (Real.cos τ : ℂ), z * (Real.sin τ : ℂ)]

/-- Radial tangent vector `∂_r N_ε^(σ)(r, τ) = (1 - i σ ε² / r²) (cos τ, sin τ)`. -/
def catenoidDr (σ ε r τ : ℝ) : Fin 2 → ℂ :=
  let dz : ℂ := (1 : ℂ) - Complex.I * (σ * ε ^ 2 / r ^ 2 : ℝ)
  ![dz * (Real.cos τ : ℂ), dz * (Real.sin τ : ℂ)]

/-- Angular tangent vector `∂_τ N_ε^(σ)(r, τ) = (r + i σ ε² / r) (-sin τ, cos τ)`. -/
def catenoidDtau (σ ε r τ : ℝ) : Fin 2 → ℂ :=
  let z : ℂ := (r : ℂ) + Complex.I * (σ * ε ^ 2 / r : ℝ)
  ![z * (-Real.sin τ : ℂ), z * (Real.cos τ : ℂ)]

/-- Radial Legendrian height `φ_neck^(σ)(ε, r) = -2 σ ε² log(r / ε)` normalized by `φ_neck(ε, ε) = 0`. -/
def catenoidHeight (σ ε r : ℝ) : ℝ :=
  -2 * σ * ε ^ 2 * Real.log (r / ε)

/-- **Theorem 5.1 (Dual-Chirality Special-Lagrangian Catenoid Necks in `ℂ²`):**
Whenever `σ² = 1`, `ε > 0`, and `r > 0`:
1. `ω₀(∂_r N_ε^(σ), ∂_τ N_ε^(σ)) = 0` (Lagrangian);
2. Complex `2 × 2` volume determinant `(∂_r N₀)(∂_τ N₁) - (∂_r N₁)(∂_τ N₀) = (r + ε⁴ / r³ : ℂ)`
   has zero imaginary part and strictly positive real part `r + ε⁴ / r³ > 0` (`θ ≡ 0`, special Lagrangian);
3. Waist Liouville density vanishes identically: `λ₀(N_ε^(σ), ∂_τ N_ε^(σ)) = 0`;
4. Radial Liouville density satisfies `λ₀(N_ε^(σ), ∂_r N_ε^(σ)) = -σ ε² / r = (1/2) ∂_r φ_neck^(σ)`. -/
theorem dual_chirality_special_lagrangian_catenoid
    (σ ε r τ : ℝ) (hσ : σ ^ 2 = 1) (hε : 0 < ε) (hr : 0 < r) :
    symplecticForm (catenoidDr σ ε r τ) (catenoidDtau σ ε r τ) = 0 ∧
    (catenoidDr σ ε r τ 0 * catenoidDtau σ ε r τ 1 -
      catenoidDr σ ε r τ 1 * catenoidDtau σ ε r τ 0) = ((r + ε ^ 4 / r ^ 3 : ℝ) : ℂ) ∧
    0 < r + ε ^ 4 / r ^ 3 ∧
    liouvilleForm (catenoidNeck σ ε r τ) (catenoidDtau σ ε r τ) = 0 ∧
    liouvilleForm (catenoidNeck σ ε r τ) (catenoidDr σ ε r τ) = -(σ * ε ^ 2 / r) ∧
    HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * catenoidHeight σ ε u) (-(σ * ε ^ 2 / r)) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsc : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
  refine ⟨?_, ?_, by positivity, ?_, ?_, ?_⟩
  · -- 1. Symplectic form vanishes
    unfold symplecticForm catenoidDr catenoidDtau
    simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  · -- 2. Complex 2x2 determinant = r + ε^4 / r^3
    unfold catenoidDr catenoidDtau
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im]
      trans ((r + σ ^ 2 * ε ^ 4 / r ^ 3) * (Real.cos τ ^ 2 + Real.sin τ ^ 2))
      · field_simp [hr_ne]; ring
      · rw [hσ, hsc]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im]
      field_simp [hr_ne]
      ring
  · -- 3. Waist Liouville density = 0
    unfold liouvilleForm symplecticForm catenoidNeck catenoidDtau
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · -- 4. Radial Liouville density = -σ ε² / r
    unfold liouvilleForm symplecticForm catenoidNeck catenoidDr
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    trans (-(σ * ε ^ 2 / r) * (Real.cos τ ^ 2 + Real.sin τ ^ 2))
    · field_simp [hr_ne]; ring
    · rw [hsc, mul_one]
  · -- 5. Derivative of (1/2) φ_neck^(σ)
    unfold catenoidHeight
    have hdiv_pos : 0 < r / ε := div_pos hr hε
    have hd_quot : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const ε⁻¹
    have hlog := hasDerivAt_comp_congr (f := Real.log) (g := fun u : ℝ => u / ε)
      (Real.hasDerivAt_log hdiv_pos.ne') hd_quot rfl
    exact ((hlog.const_mul (-2 * σ * ε ^ 2)).const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hr_ne, hε_ne])

/-- **Theorem 5.2 (Generating-Function Collar Interpolation & Multi-Neck Handle Period Formula):**
1. For any radial potential `h(r)` with `h'(r) = dh` and `h''(r) = ddh`, the graphical Legendrian
   height `Φ_h(r) = r h'(r) - 2 h(r)` satisfies `Φ_h'(r) = r h''(r) - h'(r)`; in particular, for any
   collar interpolating `(h(ε), h'(ε)) = (σ ε² log ε, σ ε)` to `(h(1), h'(1)) = (0, 0)`, the exact
   net Legendrian jump across `[ε, 1]` is `Φ_h(1) - Φ_h(ε) = -σ ε² (1 + 2 log(1/ε))`.
2. Across `m + 1` transverse crossings (`m ≥ 1`, genus `g = m + 1 ≥ 2`) between sheets `A` and `B`
   with background heights `φ_A(p_k), φ_B(p_k)` and neck jumps `Δφ_k = -2 σ_k ε_k² (1 + 2 log(1/ε_k))`,
   exactness around every handle loop `(p₀ → p_k)` holds if and only if
   `(φ_A(p_k) - φ_B(p_k)) + Δφ_k = (φ_A(p₀) - φ_B(p₀)) + Δφ₀` for all `k`. -/
theorem generating_function_gluing_and_period_obstruction
    (σ ε : ℝ) (_hε : 0 < ε) :
    (∀ (h dh : ℝ → ℝ) (r ddh : ℝ),
      HasDerivAt h (dh r) r → HasDerivAt dh ddh r →
      HasDerivAt (fun u : ℝ => u * dh u - 2 * h u) (r * ddh - dh r) r) ∧
    (∀ h0 h1 dh0 dh1 : ℝ,
      h0 = σ * ε ^ 2 * Real.log ε → dh0 = σ * ε → h1 = 0 → dh1 = 0 →
      (1 * dh1 - 2 * h1) - (ε * dh0 - 2 * h0) = -σ * ε ^ 2 * (1 + 2 * Real.log (1 / ε))) ∧
    (∀ {m : ℕ} (φA φB Δφ : Fin (m + 1) → ℝ),
      (∀ k : Fin (m + 1),
        (φA k - φA 0) - Δφ k + (φB 0 - φB k) + Δφ 0 = 0) ↔
      (∀ k : Fin (m + 1),
        (φA k - φB k) - Δφ k = (φA 0 - φB 0) - Δφ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h dh r ddh hh hdh
    have hprod := hasDerivAt_mul_congr (hasDerivAt_id r) hdh rfl
    exact hasDerivAt_sub_congr hprod (hh.const_mul 2) (by dsimp only [id]; ring)
  · intro h0 h1 dh0 dh1 hh0 hdh0 hh1 hdh1
    rw [hh0, hdh0, hh1, hdh1, one_div, Real.log_inv]
    ring
  · intro m φA φB Δφ
    constructor <;> intro hall k <;> linarith [hall k]

/-- **Theorem 5.3 (Two Analytical Neck-Pinching Barriers at Unrotated Origin Crossings):**
1. *Barrier 1 (Anisotropic-Scale Eigenfunction Cancellation):* If `L_eigen = -24` on `ψ = φ₁ - φ₂`
   (`c = 6` on `W₁ × W₁`) and `u₁ = a_coeff * ψ` solves `L_eigen * a_coeff = 12` to cancel the
   anisotropic-scale defect `-12 δ ψ`, then `a_coeff = -1/2`, and at `ψ(p₀⁺) = 1` the induced
   Legendrian shift `2 * (a_coeff * 1) = -1` annihilates the bare scaling jump `1 + 2(a_coeff * 1) = 0`.
2. *Barrier 2 (Pointwise Normal Identity & Leading-Order Neck Pinching):*
   - For all `σ` (`σ² = 1`), `ε > 0`, `r > 0`, and `τ`, the normal projection of
     `∂_{ε²} N_ε^(σ) = (i σ / r)(cos τ, sin τ)` onto `span_ℝ(i ∂_r N_ε^(σ))` equals
     `σ · (i dN_ε^(σ)(∇_g log r))` **pointwise identically** (`g_{rr} = 1 + ε⁴ / r⁴`);
   - Canceling the `c = 6` exterior defect `+6 ε² (1 + 2 log(1/ε))` via `-12 a₀ + 6 ε² (1 + 2 log(1/ε)) = 0`
     forces `a₀ = (1/2) ε² (1 + 2 log(1/ε))`, whose collar logarithmic slope
     `a₀ / log(1/ε) = ε² + ε² / (2 log(1/ε))` (for `ε ≠ 1`) has leading coefficient `+ε²`, yielding
     `ε² - ε² = 0` along `-(∂_{ε²} N_ε^(+1))^⊥`. -/
theorem origin_crossing_neck_pinching_barriers
    (σ ε r τ : ℝ) (hσ : σ ^ 2 = 1) (hε : 0 < ε) (hr : 0 < r) :
    (∀ aCoeff : ℝ, (-24 : ℝ) * aCoeff = 12 →
      aCoeff = -1 / 2 ∧ 1 + 2 * (aCoeff * 1) = 0) ∧
    (let grr := 1 + ε ^ 4 / r ^ 4
     let dNepsSq : Fin 2 → ℂ :=
       fun j => (Complex.I * (σ / r : ℝ)) * (if j = 0 then (Real.cos τ : ℂ) else (Real.sin τ : ℂ))
     let jDr : Fin 2 → ℂ := fun j => Complex.I * catenoidDr σ ε r τ j
     let jGradLogR : Fin 2 → ℂ := fun j => ((1 / (r * grr) : ℝ) : ℂ) * jDr j
     ∀ j : Fin 2,
       ((complexRealInner dNepsSq jDr / grr : ℝ) : ℂ) * jDr j = (σ : ℂ) * jGradLogR j) ∧
    (∀ a0 : ℝ, -12 * a0 + 6 * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) = 0 →
      a0 = (1 / 2 : ℝ) * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) ∧
      (Real.log (1 / ε) ≠ 0 →
        a0 / Real.log (1 / ε) = ε ^ 2 + ε ^ 2 / (2 * Real.log (1 / ε)) ∧
        ε ^ 2 - (a0 / Real.log (1 / ε) - ε ^ 2 / (2 * Real.log (1 / ε))) = 0)) := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hgrr_pos : 0 < 1 + ε ^ 4 / r ^ 4 := by positivity
  have hgrr_ne : 1 + ε ^ 4 / r ^ 4 ≠ 0 := hgrr_pos.ne'
  have hsc : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
  refine ⟨?_, ?_, ?_⟩
  · intro aCoeff heq
    have ha : aCoeff = -1 / 2 := by linarith
    exact ⟨ha, by rw [ha]; norm_num⟩
  · dsimp only
    intro j
    have hinner : complexRealInner
        (fun k : Fin 2 => (Complex.I * (σ / r : ℝ)) *
          (if k = 0 then (Real.cos τ : ℂ) else (Real.sin τ : ℂ)))
        (fun k : Fin 2 => Complex.I * catenoidDr σ ε r τ k) = σ / r := by
      unfold complexRealInner catenoidDr
      have h0 : (if (0 : Fin 2) = 0 then (Real.cos τ : ℂ) else (Real.sin τ : ℂ)) =
          (Real.cos τ : ℂ) := rfl
      have h1 : (if (1 : Fin 2) = 0 then (Real.cos τ : ℂ) else (Real.sin τ : ℂ)) =
          (Real.sin τ : ℂ) := rfl
      rw [Fin.sum_univ_two]
      dsimp only
      rw [h0, h1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      trans ((σ / r) * (Real.cos τ ^ 2 + Real.sin τ ^ 2))
      · ring
      · rw [hsc, mul_one]
    rw [hinner]
    have hcoeff : ((σ / r / (1 + ε ^ 4 / r ^ 4) : ℝ) : ℂ) =
        (σ : ℂ) * ((1 / (r * (1 + ε ^ 4 / r ^ 4)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hr_ne, hgrr_ne]
    rw [hcoeff, mul_assoc]
  · intro a0 hbal
    have ha0 : a0 = (1 / 2 : ℝ) * ε ^ 2 * (1 + 2 * Real.log (1 / ε)) := by linarith
    refine ⟨ha0, ?_⟩
    intro hlog_ne
    have hdiv : a0 / Real.log (1 / ε) = ε ^ 2 + ε ^ 2 / (2 * Real.log (1 / ε)) := by
      rw [ha0]
      field_simp [hlog_ne]
      ring
    exact ⟨hdiv, by linarith⟩

end HigherGenusShrinkers
