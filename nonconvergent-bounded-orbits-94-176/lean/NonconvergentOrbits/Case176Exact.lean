/-
Complete exact `ℚ(i√5)` Neimark–Sacker bifurcation package for Camouzis–Ladas equation #176
(`α > 0`, Conjecture 5.176.2, p. 383):

    x_{n+1} = (α + β x_n + x_{n-2}) / (C x_{n-1} + x_{n-2})

at the explicit rational boundary point `(α, β, C) = (4/3, 11/3, 1/4)`.

At `(α, β, C) = (4/3, 11/3, 1/4)`:
  * `α = 4/3 > 0` is strictly positive;
  * the unique positive equilibrium is `x̄ = 4` (with denominator `(1/4 + 1)·4 = 5`);
  * the partial derivatives at `(4, 4, 4)` are `(-3/5, -1/5, 11/15)`;
  * `15 det(zI - A)` equals `15z³ - 11z² + 3z + 9 = (5z + 3)(3z² - 4z + 3)`, sharing the
    exact quadratic unit-circle factor `3z² - 4z + 3` (`λ, λ̄ = (2 ± i√5)/3`) of `Spectrum.lean`
    with real root `-3/5 ∈ (-1, 1)`;
  * along `C` near `1/4` at fixed `(α, β) = (4/3, 11/3)`, the moving positive equilibrium
    `x̄(C) = (7 + √(61 + 12C))/(3(C + 1))` has non-real eigenvalues of squared modulus `m(C)`
    satisfying `m(1/4) = 1` and `m'(1/4) = -5/18` (`|λ|'(1/4) = -5/36`);
  * Kuznetsov's first Lyapunov coefficient `(5.54)` equals `-9587 / 2146176 < 0`.
-/
import NonconvergentOrbits.Spectrum
import NonconvergentOrbits.Linearization
import NonconvergentOrbits.Transversality
import NonconvergentOrbits.Lyapunov

noncomputable section

namespace NonconvergentOrbits.Case176

open Matrix Filter Topology
open NonconvergentOrbits.Case94 (s s_sq lam lamb star_s star_lam star_lamb q qb star_q
  companion_charpoly companion_mulVec companion_transpose_mulVec smul_sub_companion_mulVec
  dot_third abs_mul4_le inv_mulVec_of_mulVec hasStrictDerivAt_cubic normSq_of_quadratic
  exists_nonreal_root)

/-! ### (a) Moving and critical positive equilibrium for `(α, β) = (4/3, 11/3)` -/

/-- The unique positive equilibrium `x̄(C) = (7 + √(61 + 12C)) / (3(C + 1))` of equation #176
at `(α, β) = (4/3, 11/3)` for `C > 0`. -/
def xbar (C : ℝ) : ℝ :=
  (7 + Real.sqrt (61 + 12 * C)) / (3 * (C + 1))

theorem xbar_pos {C : ℝ} (hC : 0 < C) : 0 < xbar C := by
  unfold xbar
  have hrad : 0 < 61 + 12 * C := by linarith
  have hs : 0 < Real.sqrt (61 + 12 * C) := Real.sqrt_pos.mpr hrad
  positivity

theorem xbar_at_quarter : xbar (1 / 4) = 4 := by
  unfold xbar
  rw [show (61 + 12 * (1 / 4) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Quadratic equilibrium equation `3(C + 1) x̄(C)² - 14 x̄(C) - 4 = 0` for `C > 0`. -/
theorem xbar_quad_eq {C : ℝ} (hC : 0 < C) :
    3 * (C + 1) * (xbar C) ^ 2 - 14 * xbar C - 4 = 0 := by
  have hrad : 0 ≤ 61 + 12 * C := by linarith
  unfold xbar
  set sq := Real.sqrt (61 + 12 * C)
  have hsq : sq ^ 2 = 61 + 12 * C := Real.sq_sqrt hrad
  have hc : 3 * (C + 1) ≠ 0 := by positivity
  field_simp [hc]
  nlinarith [hsq]

/-- Any `x > 0` solving `3(C + 1) x² - 14 x - 4 = 0` (`C > 0`) equals `xbar C`. -/
theorem eq_xbar_of_quad {C x : ℝ} (hC : 0 < C) (hx : 0 < x)
    (hq : 3 * (C + 1) * x ^ 2 - 14 * x - 4 = 0) : x = xbar C := by
  have hrad : 0 ≤ 61 + 12 * C := by linarith
  have hsq : Real.sqrt (61 + 12 * C) ^ 2 = 61 + 12 * C := Real.sq_sqrt hrad
  have hcomp : (3 * (C + 1) * x - 7) ^ 2 = Real.sqrt (61 + 12 * C) ^ 2 := by
    rw [hsq]
    linear_combination 3 * (C + 1) * hq
  have h7 : 7 < Real.sqrt (61 + 12 * C) := by
    have : (7 : ℝ) ^ 2 < 61 + 12 * C := by linarith
    exact (Real.lt_sqrt (by norm_num)).mpr this
  have hsum_pos : 0 < (3 * (C + 1) * x - 7) + Real.sqrt (61 + 12 * C) := by
    have : 0 < 3 * (C + 1) * x := by positivity
    linarith
  have hdiff : 3 * (C + 1) * x - 7 = Real.sqrt (61 + 12 * C) := by
    nlinarith [hcomp, hsum_pos]
  unfold xbar
  have hc : 3 * (C + 1) ≠ 0 := by positivity
  rw [eq_div_iff hc]
  linarith

/-- For `C > 0` and `x > 0`, `x` is an equilibrium of `#176` at `(α, β) = (4/3, 11/3)` iff
`x = xbar C`. -/
theorem equilibrium_iff {C x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    x = (4 / 3 + (11 / 3) * x + x) / (C * x + x) ↔ x = xbar C := by
  have hden : 0 < C * x + x := by positivity
  rw [eq_div_iff hden.ne']
  constructor
  · intro h
    apply eq_xbar_of_quad hC hx
    linarith
  · rintro rfl
    have hq := xbar_quad_eq hC
    linarith

/-- At `(α, β, C) = (4/3, 11/3, 1/4)`, the unique positive equilibrium is `4`. -/
theorem equilibrium_at_quarter {x : ℝ} (hx : 0 < x) :
    x = (4 / 3 + (11 / 3) * x + x) / ((1 / 4) * x + x) ↔ x = 4 := by
  rw [equilibrium_iff (by norm_num) hx, xbar_at_quarter]

/-- At `(α, β, C) = (4/3, 11/3, 1/4)`, `(4, 4, 4)` is the unique fixed point of the 3D state map
in `(0, ∞)³`. -/
theorem fixed_point_quarter {X : ℝ × ℝ × ℝ}
    (hX : 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2) :
    (X.2.1, X.2.2, (4 / 3 + (11 / 3) * X.2.2 + X.1) / ((1 / 4) * X.2.1 + X.1)) = X ↔
      X = ((4 : ℝ), (4 : ℝ), (4 : ℝ)) := by
  rcases X with ⟨u, v, w⟩
  rcases hX with ⟨hu, _, _⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hvu, hwv, hf⟩
    have heq : (4 / 3 + (11 / 3) * u + u) / ((1 / 4) * u + u) = u := by
      rw [hwv, hvu] at hf
      exact hf
    have hu4 : u = 4 := (equilibrium_at_quarter hu).mp heq.symm
    exact ⟨hu4, hvu.trans hu4, hwv.trans (hvu.trans hu4)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-! ### Stability boundary quantity `Q(C)` at `(α, β) = (4/3, 11/3)` -/

/-- The linearized stability quantity `C x̄² + (2 - β) x̄ + β - 1` (cf. Knopf and Huang 2007,
Theorem 2, p. 1061) factors identically as `(4 - x̄(C))(x̄(C) + 1)` at `(α, β) = (4/3, 11/3)`. -/
theorem discriminant_quantity {C : ℝ} (hC : 0 < C) :
    C * (xbar C) ^ 2 + (2 - 11 / 3) * xbar C + (11 / 3 - 1)
      = (4 - xbar C) * (xbar C + 1) := by
  have hq := xbar_quad_eq hC
  linear_combination (1 / 3 : ℝ) * hq

theorem discriminant_quantity_sign {C : ℝ} (hC : 0 < C) :
    (C * (xbar C) ^ 2 + (2 - 11 / 3) * xbar C + (11 / 3 - 1) < 0 ↔ C < 1 / 4) ∧
    (C * (xbar C) ^ 2 + (2 - 11 / 3) * xbar C + (11 / 3 - 1) = 0 ↔ C = 1 / 4) := by
  rw [discriminant_quantity hC]
  have hx := xbar_pos hC
  have hq := xbar_quad_eq hC
  have hrel : 12 * (C - 1 / 4) * (xbar C) ^ 2 = (4 - xbar C) * (15 * xbar C + 4) := by
    linear_combination 4 * hq
  have hpos1 : 0 < xbar C + 1 := by linarith
  have hpos2 : 0 < 15 * xbar C + 4 := by linarith
  have hpos3 : 0 < (xbar C) ^ 2 := by positivity
  constructor
  · constructor
    · intro hneg
      have h4 : 4 - xbar C < 0 := by nlinarith
      have hprod : 12 * (C - 1 / 4) * (xbar C) ^ 2 < 0 := by
        rw [hrel]; exact mul_neg_of_neg_of_pos h4 hpos2
      nlinarith
    · intro hlt
      have hprod : (4 - xbar C) * (15 * xbar C + 4) < 0 := by
        rw [← hrel]
        have : C - 1 / 4 < 0 := by linarith
        exact mul_neg_of_neg_of_pos (by linarith) hpos3
      have h4 : 4 - xbar C < 0 := by nlinarith
      exact mul_neg_of_neg_of_pos h4 hpos1
  · constructor
    · intro hz
      have h4 : 4 - xbar C = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · linarith
      have hprod : 12 * (C - 1 / 4) * (xbar C) ^ 2 = 0 := by rw [hrel, h4, zero_mul]
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · exact absurd h hpos3.ne'
    · rintro rfl
      rw [xbar_at_quarter]
      norm_num

/-! ### (b) Linearization and characteristic polynomial -/

/-- Partial derivatives of `f(u, v, w) = (4/3 + (11/3)w + u)/(C v + u)` at `(x̄(C), x̄(C), x̄(C))`
for general `C > 0`. -/
theorem partial_derivatives {C : ℝ} (hC : 0 < C) :
    let e := xbar C
    HasDerivAt (fun u : ℝ => (4 / 3 + (11 / 3) * e + u) / (C * e + u))
      ((1 - e) / ((C + 1) * e)) e ∧
    HasDerivAt (fun v : ℝ => (4 / 3 + (11 / 3) * e + e) / (C * v + e))
      (-C / (C + 1)) e ∧
    HasDerivAt (fun w : ℝ => (4 / 3 + (11 / 3) * w + e) / (C * e + e))
      (11 / (3 * (C + 1) * e)) e := by
  intro e
  have he : 0 < e := xbar_pos hC
  have hq : 3 * (C + 1) * e ^ 2 - 14 * e - 4 = 0 := xbar_quad_eq hC
  have hc1 : C + 1 ≠ 0 := by positivity
  have he0 : e ≠ 0 := he.ne'
  have hden : C * e + e ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => 4 / 3 + (11 / 3) * e + u) 1 e :=
      (hasDerivAt_id e).const_add _
    have h2 : HasDerivAt (fun u : ℝ => C * e + u) 1 e :=
      (hasDerivAt_id e).const_add _
    convert h1.div h2 hden using 1
    have hnum_eq : 4 / 3 + (11 / 3) * e + e = (C + 1) * e ^ 2 := by linarith
    have hden_eq : C * e + e = (C + 1) * e := by ring
    rw [hnum_eq, hden_eq]
    field_simp [hc1, he0]
  · have h1 : HasDerivAt (fun _ : ℝ => 4 / 3 + (11 / 3) * e + e) 0 e :=
      hasDerivAt_const e _
    have h2 : HasDerivAt (fun v : ℝ => C * v + e) C e := by
      simpa using ((hasDerivAt_id e).const_mul C).add_const e
    convert h1.div h2 hden using 1
    have hnum_eq : 4 / 3 + (11 / 3) * e + e = (C + 1) * e ^ 2 := by linarith
    have hden_eq : C * e + e = (C + 1) * e := by ring
    rw [hnum_eq, hden_eq]
    field_simp [hc1, he0]
    ring
  · have h1 : HasDerivAt (fun w : ℝ => 4 / 3 + (11 / 3) * w + e) (11 / 3) e := by
      have h := (((hasDerivAt_id e).const_mul (11 / 3 : ℝ)).const_add (4 / 3 : ℝ)).add_const e
      simpa using h
    convert h1.div_const (C * e + e) using 1
    have hden_eq : C * e + e = (C + 1) * e := by ring
    rw [hden_eq]
    field_simp [hc1, he0]

/-- 3-variable Fréchet derivative of `f(u, v, w) = (4/3 + (11/3)w + u)/((1/4)v + u)` at `(4, 4, 4)`. -/
theorem hasFDerivAt_rhs :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      (∀ x y z : ℝ, L (x, y, z) = -(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) ∧
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => (4 / 3 + (11 / 3) * p.2.2 + p.1) / ((1 / 4) * p.2.1 + p.1)) L
        ((4 : ℝ), (4 : ℝ), (4 : ℝ)) := by
  let pu : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pv : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pw : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let a : ℝ × ℝ × ℝ := ((4 : ℝ), (4 : ℝ), (4 : ℝ))
  have hpw : HasFDerivAt pw pw a := pw.hasFDerivAt
  have hpu : HasFDerivAt pu pu a := pu.hasFDerivAt
  have hpv : HasFDerivAt pv pv a := pv.hasFDerivAt
  have hnum : HasFDerivAt (fun p : ℝ × ℝ × ℝ => 4 / 3 + (11 / 3) * p.2.2 + p.1)
      ((11 / 3 : ℝ) • pw + pu) a :=
    ((hpw.const_mul (11 / 3 : ℝ)).const_add (4 / 3 : ℝ)).add hpu
  have hden : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (1 / 4) * p.2.1 + p.1)
      ((1 / 4 : ℝ) • pv + pu) a :=
    (hpv.const_mul (1 / 4)).add hpu
  have hden0 : (1 / 4 : ℝ) * a.2.1 + a.1 ≠ 0 := by norm_num [a]
  have hinv : HasFDerivAt (fun p : ℝ × ℝ × ℝ => ((1 / 4) * p.2.1 + p.1)⁻¹)
      ((-(((1 / 4 : ℝ) * a.2.1 + a.1) ^ 2)⁻¹) • ((1 / 4 : ℝ) • pv + pu)) a :=
    (hasDerivAt_inv hden0).comp_hasFDerivAt a hden
  have hmul := hnum.mul hinv
  refine ⟨(4 / 3 + (11 / 3) * a.2.2 + a.1) •
      ((-(((1 / 4 : ℝ) * a.2.1 + a.1) ^ 2)⁻¹) • ((1 / 4 : ℝ) • pv + pu))
      + ((1 / 4 : ℝ) * a.2.1 + a.1)⁻¹ • ((11 / 3 : ℝ) • pw + pu), ?_, ?_⟩
  · intro x y z
    simp [pu, pv, pw, a]
    ring
  · have hfun : (fun p : ℝ × ℝ × ℝ => (4 / 3 + (11 / 3) * p.2.2 + p.1) / ((1 / 4) * p.2.1 + p.1))
        = fun p : ℝ × ℝ × ℝ => (4 / 3 + (11 / 3) * p.2.2 + p.1) * ((1 / 4) * p.2.1 + p.1)⁻¹ := by
      funext p
      rw [div_eq_mul_inv]
    rw [hfun]
    exact hmul

/-- The Jacobian matrix at `(α, β, C) = (4/3, 11/3, 1/4)`. -/
def A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; -3 / 5, -1 / 5, 11 / 15]

theorem charpoly_quarter (z : ℂ) :
    15 * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det
      = 15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 := by
  unfold A
  rw [companion_charpoly]
  ring

theorem charpoly_moving {C : ℝ} (hC : 0 < C) (z : ℂ) :
    let e := xbar C
    ((3 * (C + 1) * e : ℝ) : ℂ) * (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        !![0, 1, 0; 0, 0, 1;
          (((1 - e) / ((C + 1) * e) : ℝ) : ℂ), ((-C / (C + 1) : ℝ) : ℂ),
          ((11 / (3 * (C + 1) * e) : ℝ) : ℂ)]).det
      = ((3 * (C + 1) * e : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
        + ((3 * C * e : ℝ) : ℂ) * z + ((3 * (e - 1) : ℝ) : ℂ) := by
  intro e
  rw [companion_charpoly]
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast (xbar_pos hC).ne'
  have hc : ((C + 1 : ℝ) : ℂ) ≠ 0 := by
    have : (C + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  push_cast at hc ⊢
  field_simp [hc, he]
  ring

/-! ### (c), (d) Factorization, shared unit-circle roots `(2 ± i√5)/3`, and real root `-3/5` -/

theorem factorization (z : ℂ) :
    15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 = (5 * z + 3) * (3 * z ^ 2 - 4 * z + 3) := by
  ring

theorem roots_iff (z : ℂ) :
    15 * z ^ 3 - 11 * z ^ 2 + 3 * z + 9 = 0 ↔ z = -3 / 5 ∨ z = lam ∨ z = lamb := by
  rw [factorization, Case94.quadratic_factor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left
      linear_combination (1 / 5 : ℂ) * h1
    · rcases mul_eq_zero.mp h2 with h3 | h4
      · rcases mul_eq_zero.mp h3 with h5 | h6
        · norm_num at h5
        · right; left; exact sub_eq_zero.mp h6
      · right; right; exact sub_eq_zero.mp h4
  · rintro (h | h | h)
    · rw [h]; norm_num
    · rw [h]; simp
    · rw [h]; simp

theorem norm_real_root : ‖(-3 / 5 : ℂ)‖ < 1 := by
  rw [show (-3 / 5 : ℂ) = ((-3 / 5 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_lt]
  constructor <;> norm_num

/-! ### (e) Transversality at `(α, β, C) = (4/3, 11/3, 1/4)` (`m'(1/4) = -5/18`) -/

def Apar (r : ℝ) : ℝ := 3 * (1 - r)
def Bpar (r : ℝ) : ℝ := 14 * r ^ 3 - 11 * r ^ 2 + 14 * r - 3
def Dpar (r : ℝ) : ℝ := 4 * r ^ 3 + 4 * r
def discPar (r : ℝ) : ℝ := Bpar r ^ 2 - 4 * Apar r * Dpar r

def xpar (r : ℝ) : ℝ := (-Bpar r + Real.sqrt (discPar r)) / (2 * Apar r)
def Cpar176 (r : ℝ) : ℝ := (14 * xpar r + 4) / (3 * xpar r ^ 2) - 1

theorem discPar_at : discPar (-3 / 5) = (2502 / 125) ^ 2 := by
  unfold discPar Apar Bpar Dpar
  norm_num

theorem sqrt_discPar_at : Real.sqrt (discPar (-3 / 5)) = 2502 / 125 := by
  rw [discPar_at, Real.sqrt_sq (by norm_num)]

theorem xpar_at : xpar (-3 / 5) = 4 := by
  unfold xpar
  rw [sqrt_discPar_at]
  unfold Apar Bpar
  norm_num

theorem Cpar176_at : Cpar176 (-3 / 5) = 1 / 4 := by
  unfold Cpar176
  rw [xpar_at]
  norm_num

theorem hasStrictDerivAt_Apar (r : ℝ) : HasStrictDerivAt Apar (-3) r := by
  have h := hasStrictDerivAt_cubic 0 0 (-3) 3 r
  have hf : Apar = fun y : ℝ => 0 * y ^ 3 + 0 * y ^ 2 + -3 * y + 3 := by
    funext y; unfold Apar; ring
  rw [hf]
  convert h using 1
  ring

theorem hasStrictDerivAt_Bpar (r : ℝ) :
    HasStrictDerivAt Bpar (42 * r ^ 2 - 22 * r + 14) r := by
  have h := hasStrictDerivAt_cubic 14 (-11) 14 (-3) r
  have hf : Bpar = fun y : ℝ => 14 * y ^ 3 + -11 * y ^ 2 + 14 * y + -3 := by
    funext y; unfold Bpar; ring
  rw [hf]
  convert h using 1
  ring

theorem hasStrictDerivAt_Dpar (r : ℝ) :
    HasStrictDerivAt Dpar (12 * r ^ 2 + 4) r := by
  have h := hasStrictDerivAt_cubic 4 0 4 0 r
  have hf : Dpar = fun y : ℝ => 4 * y ^ 3 + 0 * y ^ 2 + 4 * y + 0 := by
    funext y; unfold Dpar; ring
  rw [hf]
  convert h using 1
  ring

theorem hasStrictDerivAt_xpar : HasStrictDerivAt xpar (-900 / 139) (-3 / 5) := by
  have hA := hasStrictDerivAt_Apar (-3 / 5)
  have hB := hasStrictDerivAt_Bpar (-3 / 5)
  have hD := hasStrictDerivAt_Dpar (-3 / 5)
  have hB2 := hB.mul hB
  have hAD := (hA.const_mul 4).mul hD
  have hdisc : HasStrictDerivAt discPar
      ((42 * (-3 / 5 : ℝ) ^ 2 - 22 * (-3 / 5) + 14) * Bpar (-3 / 5) +
        Bpar (-3 / 5) * (42 * (-3 / 5 : ℝ) ^ 2 - 22 * (-3 / 5) + 14) -
        (4 * (-3) * Dpar (-3 / 5) + 4 * Apar (-3 / 5) * (12 * (-3 / 5 : ℝ) ^ 2 + 4)))
      (-3 / 5) := by
    have h := hB2.sub hAD
    have hf : discPar = (fun y => Bpar y * Bpar y) - (fun y => (4 * Apar y) * Dpar y) := by
      funext y; unfold discPar; simp [pow_two]
    rw [hf]
    exact h
  have hdisc_ne : discPar (-3 / 5) ≠ 0 := by rw [discPar_at]; norm_num
  have hsqrt := hdisc.sqrt hdisc_ne
  have hden_ne : 2 * Apar (-3 / 5) ≠ 0 := by unfold Apar; norm_num
  have hquot := (hB.neg.add hsqrt).fun_div (hA.const_mul 2) hden_ne
  have hf : xpar = fun y => ((-Bpar) + fun t => Real.sqrt (discPar t)) y / (2 * Apar y) := by
    funext y; unfold xpar; simp
  rw [hf]
  refine hquot.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.add_apply, sqrt_discPar_at]
  unfold Apar Bpar Dpar
  norm_num

/-- `dC/dr = 300 / 139` at `r = -3 / 5`. -/
theorem hasStrictDerivAt_Cpar176 : HasStrictDerivAt Cpar176 (300 / 139) (-3 / 5) := by
  have hx := hasStrictDerivAt_xpar
  have hden_ne : 3 * xpar (-3 / 5) ^ 2 ≠ 0 := by rw [xpar_at]; norm_num
  have hquot : HasStrictDerivAt Cpar176 _ (-3 / 5) :=
    (((hx.const_mul 14).add_const 4).fun_div ((hx.fun_pow 2).const_mul 3) hden_ne).sub_const 1
  refine hquot.congr_deriv ?_
  rw [xpar_at]
  norm_num

/-- `dx̄/dC = -3` at `C = 1 / 4`. -/
theorem hasDerivAt_xbar : HasDerivAt xbar (-3) (1 / 4) := by
  have hlin : HasDerivAt (fun C : ℝ => 61 + 12 * C) 12 (1 / 4) := by
    have h := ((hasDerivAt_id (1 / 4 : ℝ)).const_mul 12).const_add 61
    simpa using h
  have hrad_ne : (61 + 12 * (1 / 4 : ℝ)) ≠ 0 := by norm_num
  have hsqrt := hlin.sqrt hrad_ne
  have hnum := hsqrt.const_add 7
  have hden : HasDerivAt (fun C : ℝ => 3 * (C + 1)) 3 (1 / 4) := by
    have h := ((hasDerivAt_id (1 / 4 : ℝ)).add_const 1).const_mul 3
    simpa using h
  have hden_ne : 3 * ((1 / 4 : ℝ) + 1) ≠ 0 := by norm_num
  have hquot := hnum.fun_div hden hden_ne
  have hf : xbar = fun C : ℝ => (7 + Real.sqrt (61 + 12 * C)) / (3 * (C + 1)) := rfl
  rw [hf]
  convert hquot using 1
  rw [show (61 + 12 * (1 / 4 : ℝ)) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact polynomial elimination identity connecting `(Cpar176 r, xpar r)` and `P_{176}(C, r)`. -/
theorem charpoly_elim_identity (C x r : ℝ) :
    x * (3 * (C + 1) * x * r ^ 3 - 11 * r ^ 2 + 3 * C * x * r + 3 * (x - 1))
      = (r ^ 3 + r) * (3 * (C + 1) * x ^ 2 - 14 * x - 4)
        + (Apar r * x ^ 2 + Bpar r * x + Dpar r) := by
  unfold Apar Bpar Dpar
  ring

theorem xpar_quad_eq {r : ℝ} (hA : Apar r ≠ 0) (hdisc : 0 ≤ discPar r) :
    Apar r * (xpar r) ^ 2 + Bpar r * xpar r + Dpar r = 0 := by
  have hA2 : 2 * Apar r ≠ 0 := mul_ne_zero two_ne_zero hA
  unfold xpar
  set sq := Real.sqrt (discPar r)
  have hsq : sq ^ 2 = Bpar r ^ 2 - 4 * Apar r * Dpar r := Real.sq_sqrt hdisc
  field_simp [hA2]
  nlinarith [hsq]

theorem transversality_factor :
    ∃ r m : ℝ → ℝ,
      r (1 / 4) = -3 / 5 ∧ m (1 / 4) = 1 ∧
      HasDerivAt r (139 / 300) (1 / 4) ∧ HasDerivAt m (-5 / 18) (1 / 4) ∧
      (∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∀ z : ℂ,
          ((3 * (C + 1) * xbar C : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar C : ℝ) : ℂ) * z + ((3 * (xbar C - 1) : ℝ) : ℂ)
            = ((3 * (C + 1) * xbar C : ℝ) : ℂ) * (z - (r C : ℂ)) *
                (z ^ 2 - ((11 / (3 * (C + 1) * xbar C) - r C : ℝ) : ℂ) * z + (m C : ℂ))) ∧
        (11 / (3 * (C + 1) * xbar C) - r C) ^ 2 < 4 * m C) := by
  have h0 : (300 / 139 : ℝ) ≠ 0 := by norm_num
  have hS := hasStrictDerivAt_Cpar176
  set r : ℝ → ℝ := hS.localInverse Cpar176 (300 / 139) (-3 / 5) h0 with hr_def
  have hr_at' : r (Cpar176 (-3 / 5)) = -3 / 5 := (hS.eventually_left_inverse h0).self_of_nhds
  have hr_at : r (1 / 4) = -3 / 5 := by rw [← Cpar176_at]; exact hr_at'
  have hr_right : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), Cpar176 (r C) = C := by
    have := hS.eventually_right_inverse h0
    rwa [Cpar176_at] at this
  have hr_strict : HasStrictDerivAt r (300 / 139 : ℝ)⁻¹ (Cpar176 (-3 / 5)) := hS.to_localInverse h0
  have hr_deriv : HasDerivAt r (139 / 300) (1 / 4) := by
    have := hr_strict.hasDerivAt
    rw [Cpar176_at] at this
    convert this using 1
    norm_num
  have hr_cont : ContinuousAt r (1 / 4) := hr_deriv.continuousAt
  have hxbar_deriv := hasDerivAt_xbar
  have hxbar_cont : ContinuousAt xbar (1 / 4) := hxbar_deriv.continuousAt
  set m : ℝ → ℝ := fun C => -(xbar C - 1) / ((C + 1) * xbar C * r C) with hm_def
  have hm_at : m (1 / 4) = 1 := by
    simp only [hm_def, xbar_at_quarter, hr_at]
    norm_num
  have hm_deriv : HasDerivAt m (-5 / 18) (1 / 4) := by
    have hnum := (hxbar_deriv.sub_const 1).neg
    have hC1 : HasDerivAt (fun C : ℝ => C + 1) 1 (1 / 4) :=
      (hasDerivAt_id (1 / 4 : ℝ)).add_const 1
    have hden := (hC1.mul hxbar_deriv).mul hr_deriv
    have hden_ne : (((fun C : ℝ => C + 1) * xbar) * r) (1 / 4) ≠ 0 := by
      simp only [Pi.mul_apply, xbar_at_quarter, hr_at]; norm_num
    have hquot : HasDerivAt
        (fun y : ℝ => (-fun x : ℝ => xbar x - 1) y / (((fun C : ℝ => C + 1) * xbar) * r) y)
        _ (1 / 4) := hnum.fun_div hden hden_ne
    have hf : m =
        fun y : ℝ => (-fun x : ℝ => xbar x - 1) y / (((fun C : ℝ => C + 1) * xbar) * r) y := by
      funext C; simp [hm_def, mul_assoc]
    rw [hf]
    refine hquot.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply, xbar_at_quarter, hr_at]
    norm_num
  have hm_cont : ContinuousAt m (1 / 4) := hm_deriv.continuousAt
  have hxpar_cont : ContinuousAt xpar (-3 / 5) := hasStrictDerivAt_xpar.hasDerivAt.continuousAt
  have e_Cpos : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C :=
    eventually_gt_nhds (by norm_num)
  have e_r0 : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), r C ≠ 0 :=
    hr_cont.eventually_ne (by rw [hr_at]; norm_num)
  have e_A : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), Apar (r C) ≠ 0 := by
    have hc : ContinuousAt (fun C : ℝ => Apar (r C)) (1 / 4) :=
      ((hasStrictDerivAt_Apar (r (1 / 4))).hasDerivAt.continuousAt).comp hr_cont
    exact hc.eventually_ne (by rw [hr_at]; unfold Apar; norm_num)
  have e_disc0 : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < discPar (r C) := by
    have hp : Continuous discPar := by unfold discPar Apar Bpar Dpar; fun_prop
    have hc : ContinuousAt (fun C : ℝ => discPar (r C)) (1 / 4) := hp.continuousAt.comp hr_cont
    exact continuousAt_const.eventually_lt hc (by rw [hr_at, discPar_at]; norm_num)
  have e_xpar : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < xpar (r C) := by
    have hc : ContinuousAt (fun C : ℝ => xpar (r C)) (1 / 4) := by
      rw [← hr_at] at hxpar_cont
      exact hxpar_cont.comp hr_cont
    exact continuousAt_const.eventually_lt hc (by rw [hr_at, xpar_at]; norm_num)
  have e_qdisc : ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ),
      (11 / (3 * (C + 1) * xbar C) - r C) ^ 2 < 4 * m C := by
    have hden_cont : ContinuousAt (fun C : ℝ => 3 * (C + 1) * xbar C) (1 / 4) :=
      (((continuousAt_id.add continuousAt_const).const_mul 3).mul hxbar_cont)
    have hden_ne : 3 * ((1 / 4 : ℝ) + 1) * xbar (1 / 4) ≠ 0 := by
      rw [xbar_at_quarter]; norm_num
    have hs_cont : ContinuousAt (fun C : ℝ => (11 / (3 * (C + 1) * xbar C) - r C) ^ 2) (1 / 4) :=
      ((continuousAt_const.div hden_cont hden_ne).sub hr_cont).pow 2
    exact hs_cont.eventually_lt (continuousAt_const.mul hm_cont)
      (by rw [xbar_at_quarter, hr_at, hm_at]; norm_num)
  refine ⟨r, m, hr_at, hm_at, hr_deriv, hm_deriv, ?_⟩
  filter_upwards [e_Cpos, hr_right, e_r0, e_A, e_disc0, e_xpar, e_qdisc] with
    C hCpos hCr hr0 hA hdisc0 hxpar0 hqdisc
  refine ⟨hCpos, ?_, hqdisc⟩
  intro z
  have hxpar_quad : 3 * (C + 1) * (xpar (r C)) ^ 2 - 14 * xpar (r C) - 4 = 0 := by
    unfold Cpar176 at hCr
    have hx2 : 3 * (xpar (r C)) ^ 2 ≠ 0 := by positivity
    have h1 : (14 * xpar (r C) + 4) / (3 * (xpar (r C)) ^ 2) = C + 1 := by linarith
    rw [div_eq_iff hx2] at h1
    linarith
  have hx_eq : xpar (r C) = xbar C := eq_xbar_of_quad hCpos hxpar0 hxpar_quad
  have hr_quad : Apar (r C) * (xbar C) ^ 2 + Bpar (r C) * xbar C + Dpar (r C) = 0 := by
    rw [← hx_eq]
    exact xpar_quad_eq hA hdisc0.le
  have hroot : 3 * (C + 1) * xbar C * (r C) ^ 3 - 11 * (r C) ^ 2
      + 3 * C * xbar C * r C + 3 * (xbar C - 1) = 0 := by
    have helim := charpoly_elim_identity C (xbar C) (r C)
    rw [xbar_quad_eq hCpos, mul_zero, zero_add, hr_quad] at helim
    have hxbar_ne : xbar C ≠ 0 := (xbar_pos hCpos).ne'
    exact (mul_eq_zero.mp helim).resolve_left hxbar_ne
  set e := xbar C
  have he_ne : e ≠ 0 := (xbar_pos hCpos).ne'
  have hc_ne : C + 1 ≠ 0 := by positivity
  have hm1 : 3 * (C + 1) * e * r C * m C = -3 * (e - 1) := by
    change 3 * (C + 1) * e * r C * (-(e - 1) / ((C + 1) * e * r C)) = -3 * (e - 1)
    field_simp [hc_ne, he_ne, hr0]
  set sv := 11 / (3 * (C + 1) * e) - r C
  have hsv : 3 * (C + 1) * e * (sv + r C) = 11 := by
    simp only [sv]
    field_simp [hc_ne, he_ne]
    ring
  have hm2 : 3 * (C + 1) * e * (m C + r C * sv) = 3 * C * e := by
    have hmul : r C * (3 * (C + 1) * e * (m C + r C * sv) - 3 * C * e) = 0 := by
      linear_combination hm1 + (r C) ^ 2 * hsv - hroot
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr0)
  have hm1' : (((3 * (C + 1) * e : ℝ) : ℂ) * (r C : ℂ) * (m C : ℂ))
      = -((3 * (e - 1) : ℝ) : ℂ) := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) hm1
    push_cast at h ⊢
    linear_combination h
  have hsv' : (((3 * (C + 1) * e : ℝ) : ℂ) * ((sv : ℂ) + (r C : ℂ))) = 11 := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) hsv
    push_cast at h ⊢
    linear_combination h
  have hm2' : (((3 * (C + 1) * e : ℝ) : ℂ) * ((m C : ℂ) + (r C : ℂ) * (sv : ℂ)))
      = ((3 * C * e : ℝ) : ℂ) := by
    have h := congrArg (fun t : ℝ => (t : ℂ)) hm2
    push_cast at h ⊢
    linear_combination h
  linear_combination z ^ 2 * hsv' - z * hm2' + hm1'

theorem transversality_modulus :
    ∃ m : ℝ → ℝ,
      m (1 / 4) = 1 ∧ HasDerivAt m (-5 / 18) (1 / 4) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∃ z : ℂ, z.im ≠ 0 ∧
          ((3 * (C + 1) * xbar C : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar C : ℝ) : ℂ) * z + ((3 * (xbar C - 1) : ℝ) : ℂ) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          ((3 * (C + 1) * xbar C : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar C : ℝ) : ℂ) * z + ((3 * (xbar C - 1) : ℝ) : ℂ) = 0 →
          Complex.normSq z = m C := by
  obtain ⟨r, m, _, hm_at, _, hm_deriv, hev⟩ := transversality_factor
  refine ⟨m, hm_at, hm_deriv, ?_⟩
  filter_upwards [hev] with C ⟨hCpos, hF, hd⟩
  have hlead : ((3 * (C + 1) * xbar C : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 3 * (C + 1) * xbar C := by have := xbar_pos hCpos; positivity
    exact_mod_cast this.ne'
  refine ⟨hCpos, ?_, ?_⟩
  · obtain ⟨z, hz, hq⟩ := exists_nonreal_root hd
    exact ⟨z, hz, by rw [hF z, hq, mul_zero]⟩
  · intro z hz hP
    rw [hF z] at hP
    rcases mul_eq_zero.mp hP with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hlead
      · exfalso
        apply hz
        have := congrArg Complex.im (sub_eq_zero.mp h')
        simpa using this
    · exact normSq_of_quadratic hz h

theorem transversality_norm :
    ∃ ρ : ℝ → ℝ,
      ρ (1 / 4) = 1 ∧ HasDerivAt ρ (-5 / 36) (1 / 4) ∧
      ∀ᶠ C : ℝ in 𝓝 (1 / 4 : ℝ), 0 < C ∧
        (∃ z : ℂ, z.im ≠ 0 ∧
          ((3 * (C + 1) * xbar C : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar C : ℝ) : ℂ) * z + ((3 * (xbar C - 1) : ℝ) : ℂ) = 0) ∧
        ∀ z : ℂ, z.im ≠ 0 →
          ((3 * (C + 1) * xbar C : ℝ) : ℂ) * z ^ 3 - 11 * z ^ 2
            + ((3 * C * xbar C : ℝ) : ℂ) * z + ((3 * (xbar C - 1) : ℝ) : ℂ) = 0 →
          ‖z‖ = ρ C := by
  obtain ⟨m, hm_at, hm_deriv, hev⟩ := transversality_modulus
  refine ⟨fun C => Real.sqrt (m C), by show Real.sqrt (m (1 / 4)) = 1; rw [hm_at, Real.sqrt_one], ?_, ?_⟩
  · have h := hm_deriv.sqrt (by rw [hm_at]; norm_num)
    rw [hm_at, Real.sqrt_one] at h
    convert h using 1
    norm_num
  · filter_upwards [hev] with C ⟨hCpos, hex, hall⟩
    refine ⟨hCpos, hex, fun z hz hP => ?_⟩
    rw [Complex.norm_def, hall z hz hP]

/-! ### (f) Exact Taylor forms, normalized eigenvectors, and Lyapunov coefficient `-9587/2146176` -/

def B3s {𝕜 : Type*} [Field 𝕜] (x0 x1 x2 y0 y1 y2 : 𝕜) : 𝕜 :=
  6 / 25 * x0 * y0 + 7 / 100 * (x0 * y1 + x1 * y0) - 11 / 75 * (x0 * y2 + x2 * y0)
    + 1 / 50 * x1 * y1 - 11 / 300 * (x1 * y2 + x2 * y1)

def C3s {𝕜 : Type*} [Field 𝕜] (x0 x1 x2 y0 y1 y2 z0 z1 z2 : 𝕜) : 𝕜 :=
  -(18 / 125) * x0 * y0 * z0
    - 1 / 25 * (x0 * y0 * z1 + x0 * y1 * z0 + x1 * y0 * z0)
    + 22 / 375 * (x0 * y0 * z2 + x0 * y2 * z0 + x2 * y0 * z0)
    - 11 / 1000 * (x0 * y1 * z1 + x1 * y0 * z1 + x1 * y1 * z0)
    + 11 / 750 * (x0 * y1 * z2 + x0 * y2 * z1 + x1 * y0 * z2 + x1 * y2 * z0
        + x2 * y0 * z1 + x2 * y1 * z0)
    - 3 / 1000 * x1 * y1 * z1
    + 11 / 3000 * (x1 * y1 * z2 + x1 * y2 * z1 + x2 * y1 * z1)

def secondForm {𝕜 : Type*} [Field 𝕜] (x y : Fin 3 → 𝕜) : 𝕜 :=
  B3s (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)

def thirdForm {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) : 𝕜 :=
  C3s (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2)

theorem secondForm_comm {𝕜 : Type*} [Field 𝕜] (x y : Fin 3 → 𝕜) :
    secondForm x y = secondForm y x := by
  unfold secondForm B3s
  ring

theorem thirdForm_comm12 {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z = thirdForm y x z := by
  unfold thirdForm C3s
  ring

theorem thirdForm_comm23 {𝕜 : Type*} [Field 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z = thirdForm x z y := by
  unfold thirdForm C3s
  ring

theorem secondForm_closed {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x y : Fin 3 → 𝕜) :
    secondForm x y
      = -((-(3 / 5) * x 0 - 1 / 5 * x 1 + 11 / 15 * x 2) * ((4 * y 0 + y 1) / 20)
          + (-(3 / 5) * y 0 - 1 / 5 * y 1 + 11 / 15 * y 2) * ((4 * x 0 + x 1) / 20)) := by
  unfold secondForm B3s
  ring

theorem thirdForm_closed {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x y z : Fin 3 → 𝕜) :
    thirdForm x y z
      = 2 * ((-(3 / 5) * x 0 - 1 / 5 * x 1 + 11 / 15 * x 2) * ((4 * y 0 + y 1) / 20)
              * ((4 * z 0 + z 1) / 20)
          + (-(3 / 5) * y 0 - 1 / 5 * y 1 + 11 / 15 * y 2) * ((4 * x 0 + x 1) / 20)
              * ((4 * z 0 + z 1) / 20)
          + (-(3 / 5) * z 0 - 1 / 5 * z 1 + 11 / 15 * z 2) * ((4 * x 0 + x 1) / 20)
              * ((4 * y 0 + y 1) / 20)) := by
  unfold thirdForm C3s
  ring

theorem rhs_closed_form (x y z : ℝ) (hden : 5 + x + y / 4 ≠ 0) :
    (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / ((1 / 4) * (4 + y) + (4 + x))
      = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) / (1 + (4 * x + y) / 20) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + (4 * x + y) / 20 := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by
    intro h0
    apply hden
    rw [h0] at ht
    linarith
  have hD : (1 / 4) * (4 + y) + (4 + x) = 5 * t := by rw [ht]; ring
  have hN : 4 / 3 + (11 / 3) * (4 + z) + (4 + x)
      = 5 * (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z) + 20 * t := by rw [ht]; ring
  rw [hD, hN, ← ht]
  field_simp
  ring

/-- Quartic numerator remainder `R4_176` at `(α, β, C) = (4/3, 11/3, 1/4)`. -/
def R4 (x y z : ℝ) : ℝ :=
  3 * x ^ 4 / 125 + 13 * x ^ 3 * y / 500 - 11 * x ^ 3 * z / 375 + 21 * x ^ 2 * y ^ 2 / 2000
    - 11 * x ^ 2 * y * z / 500 + 3 * x * y ^ 3 / 1600 - 11 * x * y ^ 2 * z / 2000
    + y ^ 4 / 8000 - 11 * y ^ 3 * z / 24000

theorem taylor_identity (x y z : ℝ) (hden : 5 + x + y / 4 ≠ 0) :
    (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / ((1 / 4) * (4 + y) + (4 + x))
      = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z)
        + (1 / 2) * secondForm ![x, y, z] ![x, y, z]
        + (1 / 6) * thirdForm ![x, y, z] ![x, y, z] ![x, y, z]
        + R4 x y z / (5 + x + y / 4) := by
  have h2 : (1 / 4) * (4 + y) + (4 + x) = 5 + x + y / 4 := by ring
  rw [h2]
  show (4 / 3 + (11 / 3) * (4 + z) + (4 + x)) / (5 + x + y / 4)
      = 4 + (-(3 / 5) * x - (1 / 5) * y + (11 / 15) * z)
        + (1 / 2) * B3s x y z x y z + (1 / 6) * C3s x y z x y z x y z
        + R4 x y z / (5 + x + y / 4)
  rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  unfold B3s C3s R4
  ring

theorem taylor_remainder_bound (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |R4 x y z / (5 + x + y / 4)| ≤ (max |x| (max |y| |z|)) ^ 4 := by
  set M := max |x| (max |y| |z|) with hM
  have hxM : |x| ≤ M := le_max_left _ _
  have hyM : |y| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hzM : |z| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hD : 15 / 4 ≤ 5 + x + y / 4 := by
    have := abs_le.mp hx
    have := abs_le.mp hy
    linarith
  have e : R4 x y z = 3 * (x * x * x * x) / 125 + 13 * (x * x * x * y) / 500
      - 11 * (x * x * x * z) / 375 + 21 * (x * x * y * y) / 2000
      - 11 * (x * x * y * z) / 500 + 3 * (x * y * y * y) / 1600
      - 11 * (x * y * y * z) / 2000 + (y * y * y * y) / 8000
      - 11 * (y * y * y * z) / 24000 := by
    unfold R4
    ring
  have h1 := abs_le.mp (abs_mul4_le hxM hxM hxM hxM)
  have h2 := abs_le.mp (abs_mul4_le hxM hxM hxM hyM)
  have h3 := abs_le.mp (abs_mul4_le hxM hxM hxM hzM)
  have h4 := abs_le.mp (abs_mul4_le hxM hxM hyM hyM)
  have h5 := abs_le.mp (abs_mul4_le hxM hxM hyM hzM)
  have h6 := abs_le.mp (abs_mul4_le hxM hyM hyM hyM)
  have h7 := abs_le.mp (abs_mul4_le hxM hyM hyM hzM)
  have h8 := abs_le.mp (abs_mul4_le hyM hyM hyM hyM)
  have h9 := abs_le.mp (abs_mul4_le hyM hyM hyM hzM)
  have hR : |R4 x y z| ≤ 23 / 192 * M ^ 4 := by
    rw [e, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
  have hDpos : 0 < 5 + x + y / 4 := by linarith
  rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  nlinarith

/-- Adjoint eigenvector `p`, normalized by `⟨p, q⟩ = 1` at `(α, β, C) = (4/3, 11/3, 1/4)`. -/
def p : Fin 3 → ℂ :=
  ![29 / 108 - 13 / 540 * s, 25 / 81 + 53 / 810 * s, -25 / 108 + 19 / 108 * s]

def pb : Fin 3 → ℂ :=
  ![29 / 108 + 13 / 540 * s, 25 / 81 - 53 / 810 * s, -25 / 108 - 19 / 108 * s]

theorem char_lam : (-3 / 5 : ℂ) * 1 + (-1 / 5) * lam + 11 / 15 * lam ^ 2 = lam * lam ^ 2 := by
  unfold lam
  linear_combination ((-19 / 135 : ℂ) + (-1 / 27 : ℂ) * s) * s_sq

theorem A_mulVec_q : A *ᵥ q = lam • q := by
  unfold A
  rw [companion_mulVec]
  funext i
  fin_cases i
  · show lam = lam * 1
    ring
  · show lam ^ 2 = lam * lam
    ring
  · show (-3 / 5 : ℂ) * 1 + (-1 / 5) * lam + 11 / 15 * lam ^ 2 = lam * lam ^ 2
    exact char_lam

theorem At_mulVec_p : Aᵀ *ᵥ p = lamb • p := by
  unfold A
  rw [companion_transpose_mulVec]
  funext i
  fin_cases i
  · show (-3 / 5 : ℂ) * (-25 / 108 + 19 / 108 * s) = lamb * (29 / 108 - 13 / 540 * s)
    unfold lamb
    linear_combination ((-13 / 1620 : ℂ)) * s_sq
  · show (29 / 108 - 13 / 540 * s) + (-1 / 5 : ℂ) * (-25 / 108 + 19 / 108 * s)
        = lamb * (25 / 81 + 53 / 810 * s)
    unfold lamb
    linear_combination ((53 / 2430 : ℂ)) * s_sq
  · show (25 / 81 + 53 / 810 * s) + (11 / 15 : ℂ) * (-25 / 108 + 19 / 108 * s)
        = lamb * (-25 / 108 + 19 / 108 * s)
    unfold lamb
    linear_combination ((19 / 324 : ℂ)) * s_sq

theorem star_p : star p = pb := by
  funext i
  fin_cases i
  · show star (29 / 108 - 13 / 540 * s) = 29 / 108 + 13 / 540 * s
    rw [star_sub, star_mul', star_s, star_div₀, star_div₀]
    simp
  · show star (25 / 81 + 53 / 810 * s) = 25 / 81 - 53 / 810 * s
    rw [star_add, star_mul', star_s, star_div₀, star_div₀]
    simp
    ring
  · show star (-25 / 108 + 19 / 108 * s) = -25 / 108 - 19 / 108 * s
    rw [star_add, star_mul', star_s, star_div₀, star_div₀]
    simp
    ring

theorem p_dot_q : star p ⬝ᵥ q = 1 := by
  rw [star_p]
  simp only [dotProduct, Fin.sum_univ_three]
  show (29 / 108 + 13 / 540 * s) * 1 + (25 / 81 - 53 / 810 * s) * lam
      + (-25 / 108 - 19 / 108 * s) * lam ^ 2 = 1
  unfold lam
  linear_combination ((-611 / 4860 : ℂ) + (-19 / 972 : ℂ) * s) * s_sq

theorem p_dot_qb : star p ⬝ᵥ star q = 0 := by
  rw [star_p, star_q]
  simp only [dotProduct, Fin.sum_univ_three]
  show (29 / 108 + 13 / 540 * s) * 1 + (25 / 81 - 53 / 810 * s) * lamb
      + (-25 / 108 - 19 / 108 * s) * lamb ^ 2 = 0
  unfold lamb
  linear_combination ((361 / 4860 : ℂ) + (-19 / 972 : ℂ) * s) * s_sq

def Bvec (x y : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 0, secondForm x y]
def Cvec (x y z : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 0, thirdForm x y z]

theorem secondForm_q_qb : secondForm q qb = 91 / 270 := by
  show B3s 1 lam (lam ^ 2) 1 lamb (lamb ^ 2) = 91 / 270
  unfold B3s lam lamb
  linear_combination ((-119 / 4050 : ℂ)) * s_sq

theorem secondForm_q_q : secondForm q q = 343 / 810 - 38 / 405 * s := by
  show B3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) = 343 / 810 - 38 / 405 * s
  unfold B3s lam
  linear_combination ((-7 / 150 : ℂ) + (-11 / 4050 : ℂ) * s) * s_sq

theorem thirdForm_q_q_qb : thirdForm q q qb = -2011 / 8100 + 287 / 16200 * s := by
  show C3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) 1 lamb (lamb ^ 2) = -2011 / 8100 + 287 / 16200 * s
  unfold C3s lam lamb
  linear_combination ((311 / 13500 : ℂ) + (203 / 243000 : ℂ) * s
    + (-11 / 243000 : ℂ) * s ^ 2) * s_sq

def h11 : Fin 3 → ℂ := ![91 / 288, 91 / 288, 91 / 288]

def h20 : Fin 3 → ℂ :=
  ![351 / 1288 - 9 / 644 * s, 1 / 1288 + 79 / 644 * s, -3161 / 11592 - 11 / 828 * s]

theorem det_one_sub_A : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = 16 / 15 := by
  have h := companion_charpoly (-3 / 5) (-1 / 5) (11 / 15) 1
  rw [one_smul] at h
  unfold A
  rw [h]
  norm_num

theorem det_one_sub_A_ne : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det ≠ 0 := by
  rw [det_one_sub_A]
  norm_num

theorem det_lam_sq_sub_A :
    ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det = 5908 / 3645 - 952 / 3645 * s := by
  unfold A
  rw [companion_charpoly]
  unfold lam
  linear_combination ((-721 / 3645 : ℂ) + (236 / 3645 : ℂ) * s + (242 / 3645 : ℂ) * s ^ 2
    + (4 / 243 : ℂ) * s ^ 3 + (1 / 729 : ℂ) * s ^ 4) * s_sq

theorem det_lam_sq_sub_A_ne : ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).det ≠ 0 := by
  rw [det_lam_sq_sub_A]
  intro h
  have := congrArg Complex.re h
  norm_num [s] at this

theorem one_sub_A_mulVec_h11 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A) *ᵥ h11 = Bvec q qb := by
  have h := smul_sub_companion_mulVec 1 (-3 / 5) (-1 / 5) (11 / 15) h11
  rw [one_smul] at h
  unfold A Bvec
  rw [h, secondForm_q_qb]
  funext i
  fin_cases i
  · show (1 : ℂ) * (91 / 288) - 91 / 288 = 0
    ring
  · show (1 : ℂ) * (91 / 288) - 91 / 288 = 0
    ring
  · show -(-3 / 5 : ℂ) * (91 / 288) - (-1 / 5) * (91 / 288) + (1 - 11 / 15) * (91 / 288) = 91 / 270
    ring

theorem lam_sq_sub_A_mulVec_h20 :
    ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A) *ᵥ h20 = Bvec q q := by
  unfold A Bvec
  rw [smul_sub_companion_mulVec, secondForm_q_q]
  funext i
  fin_cases i
  · show lam ^ 2 * (351 / 1288 - 9 / 644 * s) - (1 / 1288 + 79 / 644 * s) = 0
    unfold lam
    linear_combination ((31 / 1288 : ℂ) + (-1 / 644 : ℂ) * s) * s_sq
  · show lam ^ 2 * (1 / 1288 + 79 / 644 * s) - (-3161 / 11592 - 11 / 828 * s) = 0
    unfold lam
    linear_combination ((211 / 3864 : ℂ) + (79 / 5796 : ℂ) * s) * s_sq
  · show -(-3 / 5 : ℂ) * (351 / 1288 - 9 / 644 * s) - (-1 / 5) * (1 / 1288 + 79 / 644 * s)
        + (lam ^ 2 - 11 / 15) * (-3161 / 11592 - 11 / 828 * s) = 343 / 810 - 38 / 405 * s
    unfold lam
    linear_combination ((-1259 / 34776 : ℂ) + (-11 / 7452 : ℂ) * s) * s_sq

theorem inv_h11 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q qb = h11 :=
  inv_mulVec_of_mulVec det_one_sub_A_ne one_sub_A_mulVec_h11

theorem inv_h20 : ((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q q = h20 :=
  inv_mulVec_of_mulVec det_lam_sq_sub_A_ne lam_sq_sub_A_mulVec_h20

theorem lyapunov_bracket :
    lamb * (pb ⬝ᵥ Cvec q q qb + 2 * (pb ⬝ᵥ Bvec q h11) + pb ⬝ᵥ Bvec qb h20)
      = -9587 / 1073088 + 69569 / 37558080 * s := by
  unfold Cvec Bvec
  rw [dot_third, dot_third, dot_third]
  show lamb * ((-25 / 108 - 19 / 108 * s) * C3s 1 lam (lam ^ 2) 1 lam (lam ^ 2) 1 lamb (lamb ^ 2)
      + 2 * ((-25 / 108 - 19 / 108 * s) * B3s 1 lam (lam ^ 2) (91 / 288) (91 / 288) (91 / 288))
      + (-25 / 108 - 19 / 108 * s) * B3s 1 lamb (lamb ^ 2) (351 / 1288 - 9 / 644 * s)
          (1 / 1288 + 79 / 644 * s) (-3161 / 11592 - 11 / 828 * s))
      = -9587 / 1073088 + 69569 / 37558080 * s
  unfold C3s B3s lam lamb
  linear_combination ((608117 / 2028136320 : ℂ) + (-67749457 / 101406816000 : ℂ) * s
    + (5001697 / 14486688000 : ℂ) * s ^ 2 + (176717 / 5070340800 : ℂ) * s ^ 3
    + (-209 / 78732000 : ℂ) * s ^ 4) * s_sq

/-- **The first Lyapunov coefficient for Case #176 at `(α, β, C) = (4/3, 11/3, 1/4)`**
(Kuznetsov, 3rd ed., formula (5.54), p. 187): `-9587 / 2146176 < 0`. -/
theorem lyapunov_coefficient :
    (1 / 2 : ℝ) * (star lam *
        (star p ⬝ᵥ Cvec q q (star q)
          + 2 * (star p ⬝ᵥ Bvec q (((1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q (star q)))
          + star p ⬝ᵥ Bvec (star q)
              (((lam ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A)⁻¹ *ᵥ Bvec q q))).re
      = -9587 / 2146176 := by
  rw [star_p, star_q, star_lam, inv_h11, inv_h20, lyapunov_bracket]
  simp [s]
  norm_num

end NonconvergentOrbits.Case176

end
