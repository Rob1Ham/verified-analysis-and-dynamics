/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HarmonicTraces

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open scoped Topology Laplacian RealInnerProductSpace
open CapCoordinates
namespace SphericalHarmonics

/-- The radial first and second derivatives of a positively homogeneous C²
function at scale one, taken with respect to the ambient coordinates. -/
theorem radial_homogeneous_jet {n : ℕ} {h : E n → ℝ} (k : ℕ) (x : E n)
    (hc : ContDiffAt ℝ 2 h x)
    (hom : ∀ r:ℝ, 0≤r → h (r • x)=r^k*h x) :
    fderiv ℝ h x x=(k:ℝ)*h x ∧
      iteratedFDeriv ℝ 2 h x ![x,x]=(k:ℝ)*((k:ℝ)-1)*h x := by
  let p := fun t:ℝ => x+t • x
  have curve (t:ℝ) : HasDerivAt p x t := by simpa [p] using ((hasDerivAt_id t).smul_const x).const_add x
  have p0 : p 0=x := by simp [p]
  have eq : (fun t:ℝ => h (p t)) =ᶠ[𝓝 0] (fun t => (1+t)^k*h x) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)<0)] with t ht
    simpa only [p,add_smul,one_smul] using hom (1+t) (by linarith)
  have d (j:ℕ) (t:ℝ) : HasDerivAt (fun t:ℝ => (1+t)^j*h x) ((j:ℝ)*(1+t)^(j-1)*h x) t := by
    simpa using ((((hasDerivAt_id t).const_add 1).pow j).mul_const (h x))
  have d0 := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (curve 0) p0.symm
  constructor
  · calc _ = deriv (fun t:ℝ => h (p t)) 0 := d0.deriv.symm
         _ = _ := eq.deriv_eq.trans (by simpa using (d k 0).deriv)
  · rw [←HallRim.line_second hc x]
    change deriv (deriv (fun t:ℝ => h (p t))) 0=_
    rw [eq.deriv.deriv_eq]
    have inner : deriv (fun t:ℝ => (1+t)^k*h x)=(fun t => (k:ℝ)*((1+t)^(k-1)*h x)) := by
      funext t; rw [(d k t).deriv];ring
    rw [inner,((d (k-1) 0).const_mul (k:ℝ)).deriv]
    cases k <;> simp
    ring

/-- Great-circle acceleration supplies the radial-gradient term in the
angular second derivative. The inputs need only C² regularity at the pole. -/
theorem great_circle_hessian {n:ℕ} {h : E n → ℝ} {x:E n} (hc:ContDiffAt ℝ 2 h x) (v:E n) :
    deriv (deriv (fun t:ℝ => h (SphereDimension.circle x v t))) 0 =
      iteratedFDeriv ℝ 2 h x ![v,v] - fderiv ℝ h x x := by
  let p := SphereDimension.circle x v
  let velocity := fun t:ℝ => -sin t • x + cos t • v
  have pd (t:ℝ) : HasDerivAt p (velocity t) t :=
    ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const v)
  have p0 : p 0=x := by simp [p,SphereDimension.circle]
  have v0 : velocity 0=v := by simp [velocity]
  have acc : HasDerivAt velocity (-x) 0 := by
    simpa [velocity,Pi.add_def] using (((hasDerivAt_sin (0:ℝ)).neg.smul_const x).add ((hasDerivAt_cos (0:ℝ)).smul_const v))
  have tends : Tendsto p (𝓝 0) (𝓝 x) := by simpa [p0] using (pd 0).continuousAt.tendsto
  obtain ⟨J,⟨U,hU,der⟩,smooth⟩ := contDiffAt_succ_iff_hasFDerivAt (n:=1) |>.mp hc
  have je : J =ᶠ[𝓝 x] fderiv ℝ h := by
    filter_upwards [hU] with y hy using (der y hy).fderiv.symm
  have eq : deriv (fun t => h (p t)) =ᶠ[𝓝 0] (fun t => J (p t) (velocity t)) := by
    filter_upwards [tends.eventually hU] with t ht using ((der _ ht).comp_hasDerivAt t (pd t)).deriv
  have dJ := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have cp := (show HasFDerivAt J (fderiv ℝ J x) (p 0) by simpa [p0] using dJ).comp_hasDerivAt 0 (pd 0)
  have out := (cp.clm_apply acc).deriv
  simp only [Function.comp_apply] at out
  change deriv (deriv (fun t => h (p t))) 0=_
  rw [eq.deriv_eq,out,iteratedFDeriv_two_apply,←je.fderiv_eq,p0,v0,je.eq_of_nhds]
  simp [sub_eq_add_neg]

/-- A complete ambient orthonormal frame with its leading vector pointing
radially. The remaining m directions form the unit tangent frame at x. -/
def radialFrame {m:ℕ} (x : SpherePoisson.S (m+1)) : OrthonormalBasis (Fin (m+1)) ℝ (E (m+1)) :=
  let b := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  b.map (Submodule.reflection (ℝ ∙ (b 0-(x:E (m+1))))ᗮ)

theorem radialFrame_zero {m:ℕ} (x : SpherePoisson.S (m+1)) : radialFrame x 0=(x:E (m+1)) := by
  let b := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  exact Submodule.reflection_sub ((b.norm_eq_one 0).trans (ConeSurface.unit_norm x).symm)

theorem radialFrame_circle {m:ℕ} (x : SpherePoisson.S (m+1)) (i:Fin m) (t:ℝ) :
    ‖SphereDimension.circle (x:E (m+1)) (radialFrame x i.succ) t‖=1 := by
  apply SphereDimension.circle_on_sphere (ConeSurface.unit_norm x) ((radialFrame x).norm_eq_one _)
  rw [←radialFrame_zero x]
  exact (radialFrame x).orthonormal.inner_eq_zero (Fin.succ_ne_zero i).symm

/-- The actual unit-speed great-circle Hessian trace of an ambient homogeneous
harmonic function, in any orthonormal frame whose first vector is x. -/
theorem angular_homogeneous_trace {m:ℕ} (k:ℕ) {h:E (m+1) → ℝ} (x : SpherePoisson.S (m+1))
    (harm : HarmonicAt h (x:E (m+1))) (hom : ∀ r:ℝ, 0≤r → h (r • (x:E (m+1)))=r^k*h x)
    (b : OrthonormalBasis (Fin (m+1)) ℝ (E (m+1))) (base : b 0=(x:E (m+1))) :
    ∑ i:Fin m, deriv (deriv (fun t:ℝ => h (SphereDimension.circle (x:E (m+1)) (b i.succ) t))) 0 =
      -((k:ℝ)*(k+(m+1)-2))*h x := by
  have vanish : Δ h (x:E (m+1))=0 := harm.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis h b] at vanish
  change ∑ j:Fin (m+1), iteratedFDeriv ℝ 2 h (x:E (m+1)) ![b j,b j] = 0 at vanish
  rw [Fin.sum_univ_succ,base] at vanish
  obtain ⟨first,second⟩ := radial_homogeneous_jet k (x:E (m+1)) harm.1 hom
  simp only [great_circle_hessian harm.1,first,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [second] at vanish
  linarith only [vanish]

/-- Positive homogeneity extends the unit-ball harmonicity hypothesis across
its boundary. The dilation can be chosen separately at each ambient point. -/
theorem harmonic_from_ball {n:ℕ} (k:ℕ) {h:E n → ℝ} (hh:HarmonicOnNhd h (ball 0 1))
    (hom:∀ (r:ℝ) (z:E n), 0≤r → h (r • z)=r^k*h z) : HarmonicOnNhd h univ := by
  intro x _
  let R := 1+‖x‖
  have rp : 0<R := by dsimp [R];positivity
  have small : HallPoisson.similarity 0 R⁻¹ x∈ball 0 1 :=
    (HallPoisson.scale_ball rp (0:E n) x).mpr (mem_ball_zero_iff.mpr (by dsimp [R];linarith))
  have inside := HallPoisson.similarity_harmonic (0:E n) R⁻¹ isOpen_ball hh x small
  have shrink := inside.const_smul (c:=(R⁻¹^k)⁻¹)
  have eq : (R⁻¹^k)⁻¹ • (h ∘ HallPoisson.similarity 0 R⁻¹) = h := by
    funext z
    change (R⁻¹^k)⁻¹*h (R⁻¹ • (z-0))=h z
    rw [sub_zero,hom _ z (inv_pos.mpr rp).le,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (inv_pos.mpr rp).ne'),one_mul]
  rwa [eq] at shrink

private theorem second_finite_sum {ι:Type*} (s:Finset ι) (c:ι → ℝ) (g:ι → ℝ → ℝ)
    (smooth : ∀ i∈s, ContDiff ℝ 2 (g i)) (t:ℝ) :
    deriv (deriv (fun u => ∑ i∈s,c i*g i u)) t = ∑ i∈s,c i*deriv (deriv (g i)) t := by
  have first : deriv (fun u => ∑ i∈s,c i*g i u) = fun u => ∑ i∈s,c i*deriv (g i) u := by
    funext u
    exact (HasDerivAt.fun_sum (u:=s) (fun i hi => (((smooth i hi).differentiable (by norm_num) u).hasDerivAt.const_mul (c i)))).deriv
  rw [first]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i hi
  have d : ContDiff ℝ 1 (deriv (g i)) := (smooth i hi).deriv'
  exact ((d.differentiable (by norm_num) t).hasDerivAt.const_mul (c i))

/-- Every finite signed expansion in homogeneous harmonic functions gives
an explicit classical solution of the heat equation. The same full tangent
frame at x works at every time and for every degree in the expansion. -/
theorem finite_heat_equation {m : ℕ} {ι:Type*} (s:Finset ι) (k:ι → ℕ)
    (h:ι → E (m+1) → ℝ) (harm:∀ i∈s, HarmonicOnNhd (h i) (ball 0 1))
    (hom:∀ i∈s, ∀ (r:ℝ) (z:E (m+1)), 0≤r → h i (r • z)=r^(k i)*h i z)
    (x:SpherePoisson.S (m+1)) :
    let eigen (i:ι) := (k i:ℝ)*(k i+(m+1)-2)
    let v (t:ℝ) (z:E (m+1)) := ∑ i∈s, exp (-(eigen i)*t)*h i z
    v 0 x=∑ i∈s,h i x ∧ ∀ t:ℝ, HasDerivAt (fun u => v u x)
      (∑ j:Fin m, deriv (deriv (fun u => v t (SphereDimension.circle (x:E (m+1)) (radialFrame x j.succ) u))) 0) t := by
  dsimp only
  refine ⟨by simp,fun t => ?_⟩
  let eigen (i:ι) := (k i:ℝ)*(k i+(m+1)-2)
  let C (i:ι) := exp (-(eigen i)*t)
  let great (j:Fin m) := SphereDimension.circle (x:E (m+1)) (radialFrame x j.succ)
  have full (i:ι) (hi:i∈s) := harmonic_from_ball (k i) (harm i hi) (hom i hi)
  have smooth (i:ι) (hi:i∈s) (j:Fin m) : ContDiff ℝ 2 (fun u => h i (great j u)) := by
    have ch : ContDiff ℝ 2 (h i) := contDiffOn_univ.mp (full i hi).contDiffOn
    exact ch.comp (show ContDiff ℝ 2 (fun u:ℝ => cos u • (x:E (m+1)) + sin u • (radialFrame x j.succ)) by fun_prop)
  have trace (i:ι) (hi:i∈s) : (∑ j:Fin m, deriv (deriv (fun u => h i (great j u))) 0) = -(eigen i)*h i x :=
    angular_homogeneous_trace (k i) x (full i hi _ (mem_univ _)) (fun r hr => hom i hi r x hr)
      (radialFrame x) (radialFrame_zero x)
  have sumtrace : (∑ j:Fin m, deriv (deriv (fun u => ∑ i∈s,C i*h i (great j u))) 0) =
      ∑ i∈s,C i*(-(eigen i)*h i x) := by
    simp_rw [fun j => second_finite_sum s C (fun i u => h i (great j u)) (fun i hi => smooth i hi j) 0]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.mul_sum,trace i hi]
  change HasDerivAt (fun u => ∑ i∈s,exp (-(eigen i)*u)*h i x)
    (∑ j:Fin m, deriv (deriv (fun u => ∑ i∈s,C i*h i (great j u))) 0) t
  rw [sumtrace]
  apply HasDerivAt.fun_sum
  intro i hi
  convert (((hasDerivAt_id t).const_mul (-(eigen i))).exp.mul_const (h i x)) using 1 <;> simp [C]
  ring

/-- On the circle the eigenvalue is -k², including k=0. -/
theorem circle_eigenvalue (k:ℕ) {h:E 2 → ℝ} (x:SpherePoisson.S 2)
    (harm:HarmonicAt h (x:E 2)) (hom:∀r:ℝ, 0≤r → h (r • (x:E 2))=r^k*h x) :
    deriv (deriv (fun t:ℝ => h (SphereDimension.circle (x:E 2) (radialFrame x (1:Fin 2)) t))) 0 =
      -(k:ℝ)^2*h x := by
  have q := angular_homogeneous_trace (m:=1) k x harm hom (radialFrame x) (radialFrame_zero x)
  simpa only [Fin.sum_univ_one,Nat.cast_one,Fin.succ_zero_eq_one,show (k:ℝ)+(1+1)-2=k by ring,pow_two] using q

/-- A constant temperature has zero angular heat generator in every dimension. -/
theorem constant_angular_trace {m:ℕ} (c:ℝ) (x:SpherePoisson.S (m+1)) :
    ∑ j:Fin m, deriv (deriv (fun t:ℝ => (fun _:E (m+1) => c)
      (SphereDimension.circle (x:E (m+1)) (radialFrame x j.succ) t))) 0 = 0 := by
  simp

/-- On the actual finite harmonic span, the classical heat solution starts at
the given datum, and its time integral is the geometric sphere Poisson kernel
at the exact radius exp(-l). No heat multiplier identity is assumed. -/
theorem classical_heat_subordination {m:ℕ} (hm:1≤m) {ι:Type*} (s:Finset ι) (k:ι → ℕ)
    (h:ι → E (m+1) → ℝ) (harm:∀ i∈s, HarmonicOnNhd (h i) (ball 0 1))
    (hom:∀ i∈s, ∀ (r:ℝ) (z:E (m+1)), 0≤r → h i (r • z)=r^(k i)*h i z)
    (x:SpherePoisson.S (m+1)) {l:ℝ} (lp:0<l) :
    let v (t:ℝ) (z:E (m+1)) := ∑ i∈s, exp (-((k i:ℝ)*(k i+(m+1)-2))*t)*h i z
    (v 0 x=∑ i∈s,h i x ∧ ∀ t:ℝ, HasDerivAt (fun u => v u x)
      (∑ j:Fin m, deriv (deriv (fun u => v t (SphereDimension.circle (x:E (m+1)) (radialFrame x j.succ) u))) 0) t) ∧
    SpherePoisson.extension (fun y => ∑ i∈s, h i y) (exp (-l)) x =
      ∫ t in Ioi (0:ℝ), SphericalLaplace.density ((((m+1:ℕ):ℝ)-2)/2) l t * v t x := by
  refine ⟨finite_heat_equation s k h harm hom x,?_⟩
  have cont (i:ι) (hi:i∈s) : ContinuousOn (h i) (closedBall 0 1) :=
    ((harmonic_from_ball (k i) (harm i hi) (hom i hi)).continuousOn.mono (subset_univ _))
  simpa only [Nat.cast_add,Nat.cast_one] using finite_subordination (n:=m+1) (by omega) s k h cont harm hom lp x

def planarQuadratic (z:E 2) := (z 0)^2-(z 1)^2

theorem planar_quadratic_harmonic : HarmonicOnNhd planarQuadratic univ := by
  have d (i:Fin 2) : ContDiff ℝ 2 (fun z:E 2 => z i) := (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff
  have smooth : ContDiff ℝ 2 planarQuadratic := ((d 0).pow 2).sub ((d 1).pow 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  intro z _
  refine ⟨smooth.contDiffAt,?_⟩
  filter_upwards with y
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis planarQuadratic b]
  change (∑ i:Fin 2, iteratedFDeriv ℝ 2 planarQuadratic y ![b i,b i])=0
  rw [Fin.sum_univ_two,←HallRim.line_second smooth.contDiffAt (b 0),←HallRim.line_second smooth.contDiffAt (b 1)]
  have along₀ : (fun t:ℝ => planarQuadratic (y+t • b 0)) = fun t => (y 0+t)^2-(y 1)^2 := by
    funext t;simp [b,planarQuadratic,EuclideanSpace.single]
  have along₁ : (fun t:ℝ => planarQuadratic (y+t • b 1)) = fun t => (y 0)^2-(y 1+t)^2 := by
    funext t;simp [b,planarQuadratic,EuclideanSpace.single]
  rw [along₀,along₁]
  have pos : deriv (fun t:ℝ => (y 0+t)^2-(y 1)^2) = fun t => 2*(y 0+t) := by
    funext t;simpa using ((((hasDerivAt_id t).const_add (y 0)).pow 2).sub_const ((y 1)^2)).deriv
  have neg : deriv (fun t:ℝ => (y 0)^2-(y 1+t)^2) = fun t => -(2*(y 1+t)) := by
    funext t;simpa using ((((hasDerivAt_id t).const_add (y 1)).pow 2).const_sub ((y 0)^2)).deriv
  have p2 : deriv (fun t:ℝ => 2*(y 0+t)) 0=2 := by
    simp
  have n2 : deriv (fun t:ℝ => -(2*(y 1+t))) 0= -2 := by
    simp
  rw [pos,neg,p2,n2];ring

theorem planar_quadratic_eigenvalue (x:SpherePoisson.S 2) :
    deriv (deriv (fun t:ℝ => planarQuadratic (SphereDimension.circle (x:E 2) (radialFrame x (1:Fin 2)) t))) 0 =
      -4*planarQuadratic x := by
  have hom (r:ℝ) (_:0≤r) : planarQuadratic (r • (x:E 2))=r^2*planarQuadratic x := by
    simp [planarQuadratic,mul_pow];ring
  have q := circle_eigenvalue 2 x (planar_quadratic_harmonic _ (mem_univ _)) hom
  norm_num at q
  simpa only [neg_mul] using q

/-- A second calculation at the coordinate pole, independent of the trace formula. -/
theorem planar_quadratic_great_circle (t:ℝ) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    planarQuadratic (SphereDimension.circle (b 0) (b 1) t)=cos (2*t) := by
  dsimp only [planarQuadratic]
  simp [SphereDimension.circle,EuclideanSpace.basisFun_apply,EuclideanSpace.single,Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]
end SphericalHarmonics
