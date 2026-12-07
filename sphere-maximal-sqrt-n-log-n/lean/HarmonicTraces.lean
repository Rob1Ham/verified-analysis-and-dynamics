/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import PoissonAverages
import BallReplacement
import PublishedPoisson
import ZeroMass
import Dimension

noncomputable section
open Set Metric MeasureTheory InnerProductSpace Real
open CapCoordinates
namespace SphericalHarmonics

section Dirichlet
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] [MeasurableSpace F] [BorelSpace F]

private theorem unit_data_reproduction {u : F → ℝ} (uc : ContinuousOn u (closedBall 0 1))
    (hu : HarmonicOnNhd u (ball 0 1)) (bounds : ∀ z∈sphere 0 1, u z∈Icc 0 1)
    {x : F} (hx : x∈ball 0 1) :
    u x=HallPoisson.extension (fun θ : HallPoisson.Dir F => u θ) x := by
  obtain ⟨fc,fh,agree⟩ := HallPoisson.ballFill_data zero_lt_one (0:F) uc bounds
  have eq := closure_ball (0:F) one_ne_zero
  have cd : IsCompact (closure (ball (0:F) 1)) := eq ▸ isCompact_closedBall 0 1
  rw [←eq] at fc uc
  have uv := HallPoisson.weak_maximum isOpen_ball cd (uc.sub fc) (hu.sub fh)
    (fun p hp => sub_nonpos.mpr (agree hp).le)
  have vu := HallPoisson.weak_maximum isOpen_ball cd (fc.sub uc) (fh.sub hu)
    (fun p hp => sub_nonpos.mpr (agree hp).ge)
  have e := (sub_nonpos.mp (uv x hx)).antisymm (sub_nonpos.mp (vu x hx))
  change u x=HallPoisson.ballFill 0 1 u x at e
  simpa [HallPoisson.ballFill,hx,HallPoisson.extendBall,HallPoisson.pole,
    HallPoisson.similarity,Function.comp_def] using e

/-- The normalized surface Poisson integral recovers any signed real harmonic
function continuous to the boundary of the unit ball. -/
theorem signed_reproduction {h : F → ℝ} (hc : ContinuousOn h (closedBall 0 1))
    (hh : HarmonicOnNhd h (ball 0 1)) {x : F} (hx : x∈ball 0 1) :
    HallPoisson.extension (fun θ : HallPoisson.Dir F => h θ) x=h x := by
  let g (θ : HallPoisson.Dir F) := h θ
  have gc : Continuous g := hc.comp_continuous continuous_subtype_val (fun θ => sphere_subset_closedBall θ.property)
  obtain ⟨b,bd⟩ := isCompact_univ.exists_bound_of_continuousOn gc.continuousOn
  let B := max b 1
  have Bp : 0<B := zero_lt_one.trans_le (le_max_right _ _)
  let u (z:F) := (2*B)⁻¹*(h z+B)
  have uc : ContinuousOn u (closedBall 0 1) := continuousOn_const.mul (hc.add continuousOn_const)
  have uh : HarmonicOnNhd u (ball 0 1) := (hh.add (harmonicOnNhd_const B)).const_smul (c:=(2*B)⁻¹)
  have ub (z:F) (hz:z∈sphere 0 1) : u z∈Icc 0 1 := by
    have bnd : |h z|≤B := (bd ⟨z,hz⟩ (mem_univ _)).trans (le_max_left _ _)
    have lohi := abs_le.mp bnd
    dsimp [u];rw [←div_eq_inv_mul];exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  have repr := unit_data_reproduction uc uh ub hx
  let _ := HallPoisson.law_probability hx
  have gi : Integrable g (HallPoisson.poissonLaw x) := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←HallPoisson.law_integral hx] at repr ⊢
  change (2*B)⁻¹*(h x+B) = ∫ θ,(2*B)⁻¹*(g θ+B) ∂HallPoisson.poissonLaw x at repr
  rw [integral_const_mul,integral_add gi (integrable_const B),integral_const] at repr
  simp only [probReal_univ,one_smul] at repr
  have nz : (2*B)⁻¹ ≠ 0 := by positivity
  exact (add_right_cancel (mul_left_cancel₀ nz repr)).symm
end Dirichlet

/-- Knopf (1987), p. 78, equation (1), with its factor of total surface area
and Lebesgue surface measure, evaluated on a harmonic trace. -/
theorem geometric_reproduction {n : ℕ} (hn : 2≤n) {h : E n → ℝ}
    (hc : ContinuousOn h (closedBall 0 1)) (hh : HarmonicOnNhd h (ball 0 1))
    {r : ℝ} (hr : r∈Ico 0 1) (x : SpherePoisson.S n) :
    SpherePoisson.extension (fun θ => h θ) r x=h (r • (x:E n)) := by
  have : NeZero n := ⟨by omega⟩
  have nr : ‖r • (x:E n)‖=r := by simp [norm_smul,abs_of_nonneg hr.1]
  have inside : r • (x:E n)∈ball 0 1 := mem_ball_zero_iff.mpr (nr.trans_lt hr.2)
  rw [←signed_reproduction hc hh inside]
  unfold SpherePoisson.extension HallPoisson.extension
  rw [←integral_div]
  apply integral_congr_ae
  filter_upwards with θ
  change SpherePoisson.kernel r x θ*h θ = HallPoisson.unitKernel (r • (x:E n)) (θ:E n)*h θ/SpherePoisson.area n
  rw [HallPoisson.unit_kernel_formula,nr,finrank_euclideanSpace_fin]
  unfold SpherePoisson.kernel
  ring

/-- The actual geometric Poisson operator on the restriction of a homogeneous
harmonic function of degree k to the sphere, including the constant mode. -/
theorem homogeneous_poisson {n : ℕ} (hn : 2≤n) (k : ℕ) {h : E n → ℝ}
    (hc : ContinuousOn h (closedBall 0 1)) (hh : HarmonicOnNhd h (ball 0 1))
    (hom : ∀ (r:ℝ) (x:E n), 0≤r → h (r • x)=r^k*h x)
    {r : ℝ} (hr : r∈Ico 0 1) (x : SpherePoisson.S n) :
    SpherePoisson.extension (fun θ => h θ) r x=r^k*h x :=
  (geometric_reproduction hn hc hh hr x).trans (hom r x hr.1)

/-- Equations (7)–(13) evaluated on a homogeneous harmonic mode. The left
side integrates the geometric kernel. The time exponential on the right is
the scalar degree evolution; this result does not assume an operator identity. -/
theorem mode_subordination {n : ℕ} (hn : 2≤n) (k : ℕ) {h : E n → ℝ}
    (hc : ContinuousOn h (closedBall 0 1)) (hh : HarmonicOnNhd h (ball 0 1))
    (hom : ∀ (r:ℝ) (x:E n), 0≤r → h (r • x)=r^k*h x)
    {l : ℝ} (hl : 0<l) (x : SpherePoisson.S n) :
    SpherePoisson.extension (fun θ => h θ) (exp (-l)) x =
      ∫ t in Ioi (0:ℝ), SphericalLaplace.density (((n:ℝ)-2)/2) l t *
        (exp (-((k:ℝ)*(k+n-2))*t)*h x) := by
  have hr : exp (-l)∈Ico 0 1 := ⟨(exp_pos _).le,exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)⟩
  rw [homogeneous_poisson hn k hc hh hom hr]
  simp only [←mul_assoc,integral_mul_const,SphericalLaplace.degree_transform hn k hl,←exp_nat_mul]
  ring_nf

/-- Real time and space integrals may both be taken after finite signed
superposition. The degrees in the sum may repeat. -/
theorem finite_subordination {n : ℕ} (hn : 2≤n) {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) (h : ι → E n → ℝ)
    (hc : ∀ i∈s, ContinuousOn (h i) (closedBall 0 1))
    (hh : ∀ i∈s, HarmonicOnNhd (h i) (ball 0 1))
    (hom : ∀ i∈s, ∀ (r:ℝ) (x:E n), 0≤r → h i (r • x)=r^(k i)*h i x)
    {l : ℝ} (hl : 0<l) (x : SpherePoisson.S n) :
    SpherePoisson.extension (fun θ => ∑ i∈s, h i θ) (exp (-l)) x =
      ∫ t in Ioi (0:ℝ), SphericalLaplace.density (((n:ℝ)-2)/2) l t *
        ∑ i∈s, exp (-((k i:ℝ)*(k i+n-2))*t)*h i x := by
  let r := exp (-l)
  let a := ((n:ℝ)-2)/2
  let mode (i:ι) (t:ℝ) := exp (-((k i:ℝ)*(k i+n-2))*t)
  let K := SpherePoisson.kernel r x
  have hr : r∈Ico 0 1 := ⟨(exp_pos _).le,exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)⟩
  have space (i:ι) (hi:i∈s) : Integrable (fun θ : SpherePoisson.S n => K θ*h i θ) (SpherePoisson.μ n) := by
    have c := (hc i hi).comp_continuous continuous_subtype_val (fun θ => sphere_subset_closedBall θ.property)
    exact ((SpherePoisson.continuous_kernel hn hr x).mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have time (i:ι) (_:i∈s) : IntegrableOn (fun t => SphericalLaplace.density a l t*(mode i t*h i x)) (Ioi (0:ℝ)) := by
    have ig : IntegrableOn (fun t => SphericalLaplace.density a l t*mode i t) (Ioi (0:ℝ)) :=
      Integrable.of_integral_ne_zero ((SphericalLaplace.degree_transform hn (k i) hl).trans_ne (exp_pos _).ne')
    unfold IntegrableOn
    simpa only [mul_assoc] using ig.mul_const (h i x)
  change (∫ θ : SpherePoisson.S n, K θ*(∑ i∈s, h i θ) ∂SpherePoisson.μ n) =
    ∫ t in Ioi (0:ℝ), SphericalLaplace.density a l t*(∑ i∈s, mode i t*h i x)
  simp only [Finset.mul_sum,integral_finsetSum s space,integral_finsetSum s time]
  exact Finset.sum_congr rfl (fun i hi => mode_subordination hn (k i) (hc i hi) (hh i hi) (hom i hi) hl x)

/-- The first eigenmode is an actual classical heat solution. Its time
derivative equals the angular Hessian trace along a complete orthonormal
tangent basis. Its initial value is the prescribed sphere restriction. -/
theorem linear_heat_equation {m : ℕ} (f : E (m+1) →L[ℝ] ℝ) (x : SpherePoisson.S (m+1)) :
    let v (t:ℝ) (z:E (m+1)) := exp (-(m:ℝ)*t)*f z
    v 0 x=f x ∧ ∃ b : OrthonormalBasis (Fin m) ℝ (ℝ ∙ (x:E (m+1)))ᗮ,
      (∀ i t, ‖SphereDimension.circle (x:E (m+1)) ((b i : (ℝ ∙ (x:E (m+1)))ᗮ) : E (m+1)) t‖=1) ∧
      ∀ t:ℝ, HasDerivAt (fun u => v u x)
        (∑ i, deriv (deriv (fun u => v t (SphereDimension.circle (x:E (m+1))
          ((b i : (ℝ ∙ (x:E (m+1)))ᗮ) : E (m+1)) u))) 0) t := by
  dsimp only
  refine ⟨by simp,?_⟩
  obtain ⟨b,onSphere,trace⟩ := SphereDimension.tangent_basis_trace (x:E (m+1)) (ConeSurface.unit_norm x) f
  refine ⟨b,onSphere,fun t => ?_⟩
  have steps (i:Fin m) :
      deriv (deriv (fun u => exp (-(m:ℝ)*t)*f (SphereDimension.circle (x:E (m+1))
          ((b i : (ℝ ∙ (x:E (m+1)))ᗮ) : E (m+1)) u))) 0 = -(exp (-(m:ℝ)*t)*f x) :=
    SphereDimension.circle_second (exp (-(m:ℝ)*t) • f) _ _
  simp only [steps,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert (((hasDerivAt_id t).const_mul (-(m:ℝ))).exp.mul_const (f x)) using 1 <;> simp
  ring

/-- Subordination for the explicit classical heat solution proved above. -/
theorem linear_subordination {m : ℕ} (hm : 1≤m) (f : E (m+1) →L[ℝ] ℝ)
    {l:ℝ} (hl:0<l) (x : SpherePoisson.S (m+1)) :
    SpherePoisson.extension (fun θ => f θ) (exp (-l)) x =
      ∫ t in Ioi (0:ℝ), SphericalLaplace.density ((((m+1:ℕ):ℝ)-2)/2) l t *
        (exp (-(m:ℝ)*t)*f x) := by
  have hom (r:ℝ) (z:E (m+1)) (_:0≤r) : f (r • z)=r^1*f z := by simp
  have q := mode_subordination (n:=m+1) (by omega) 1 f.continuous.continuousOn
    ((SphereDimension.linear_harmonic f).mono (subset_univ _)) hom hl x
  simpa only [Nat.cast_one,one_mul,Nat.cast_add,show (1:ℝ)+((m:ℝ)+1)-2=m by ring] using q

/-- Li (2013), equation (1-4), applied directly to finite signed harmonic
expansions that are nonnegative on the sphere. Every comparison uses the
same universal constant and the subordination time `-log r` appropriate to
its actual radial Poisson integral. -/
theorem li_finite_time_comparison :
    ∃ C:ℝ, 0<C ∧ ∀ (n:ℕ) (_:2≤n) (x:SpherePoisson.S n) (ι:Type) (s:Finset ι)
      (k:ι → ℕ) (h:ι → E n → ℝ),
      (∀ i∈s, ContinuousOn (h i) (closedBall 0 1)) →
      (∀ i∈s, HarmonicOnNhd (h i) (ball 0 1)) →
      (∀ i∈s, ∀ (r:ℝ) (z:E n), 0≤r → h i (r • z)=r^(k i)*h i z) →
      (0≤ᵐ[SpherePoisson.μ n] (fun y:SpherePoisson.S n => ∑ i∈s, h i y)) →
      ∀ t:ℝ, 0<t → t≤2 →
      let f (y:SpherePoisson.S n) := ∑ i∈s, h i y
      let avg := (∫ y in ClosedCaps.closed x t, f y ∂SpherePoisson.μ n)/(SpherePoisson.μ n).real (ClosedCaps.closed x t)
      let U (r:ℝ) := ∫ u in Ioi (0:ℝ), SphericalLaplace.density (((n:ℝ)-2)/2) (-log r) u *
        ∑ i∈s, exp (-((k i:ℝ)*(k i+n-2))*u)*h i x
      (t≤1/sqrt (n:ℝ) → avg≤C*(n:ℝ)*U (SpherePoisson.smallRadius n t)) ∧
      (1/sqrt (n:ℝ)≤t → t≤sqrt (2*(1-1/(n:ℝ))) →
        avg≤C*(sqrt (SpherePoisson.shape n t)/t)*U (SpherePoisson.middleRadius t)) ∧
      (sqrt (2*(1-1/(n:ℝ)))≤t → avg≤C*U (1/(n:ℝ))) := by
  obtain ⟨C,cp,li⟩ := SpherePoisson.li_1_4
  refine ⟨C,cp,?_⟩
  intro n hn x ι s k h hc hh hom pos t tp high
  let f (y:SpherePoisson.S n) := ∑ i∈s, h i y
  have cont : Continuous f := continuous_finsetSum s (fun i hi =>
    (hc i hi).comp_continuous continuous_subtype_val (fun θ => sphere_subset_closedBall θ.property))
  have int := cont.integrable_of_hasCompactSupport (μ:=SpherePoisson.μ n) (HasCompactSupport.of_compactSpace _)
  have caps := li n hn x f int pos t tp high
  have rep (r:ℝ) (rp:0<r) (r1:r<1) := finite_subordination hn s k h hc hh hom (neg_pos.mpr (log_neg rp r1)) x
  simp only [neg_neg] at rep
  have n2 : (2:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have sq : 1<sqrt (n:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  constructor
  · intro small
    have inv : 1/sqrt (n:ℝ)<1 := (div_lt_one (by linarith)).mpr sq
    have rt : t<sqrt (n:ℝ) := small.trans_lt (inv.trans sq)
    have rp : 0<SpherePoisson.smallRadius n t := sub_pos.mpr ((div_lt_one (by linarith)).mpr rt)
    have rr : SpherePoisson.smallRadius n t<1 := sub_lt_self _ (div_pos tp (by linarith))
    exact (caps.1 small).trans_eq (congrArg (fun v => C*(n:ℝ)*v) (by simpa only [exp_log rp] using rep _ rp rr))
  constructor
  · intro low mid
    have q := pow_le_pow_left₀ tp.le mid 2
    have sqrtArg : 0≤2*(1-1/(n:ℝ)) := by have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) n2); linarith
    rw [sq_sqrt sqrtArg] at q
    have rp : 0<SpherePoisson.middleRadius t := by unfold SpherePoisson.middleRadius; linarith [one_div_pos.mpr np]
    have rr : SpherePoisson.middleRadius t<1 := by unfold SpherePoisson.middleRadius; nlinarith [sq_pos_of_pos tp]
    exact (caps.2.1 low mid).trans_eq (congrArg (fun v => C*(sqrt (SpherePoisson.shape n t)/t)*v) (by simpa only [exp_log rp] using rep _ rp rr))
  · intro large
    have rp := (SpherePoisson.radius hn).1
    have rr := (SpherePoisson.radius hn).2.trans_lt (by norm_num : (1:ℝ)/2<1)
    exact (caps.2.2 large).trans_eq (congrArg (fun v => C*v) (by simpa only [exp_log rp] using rep _ rp rr))
end SphericalHarmonics
