import RimTrace
import RimScale
import QuadraticLaplacian
noncomputable section
open Real Complex InnerProductSpace Filter Set
open scoped Topology RealInnerProductSpace Laplacian
namespace HallRim
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

def rimBarrier (R a b : ℝ) (u p x : E) := √(physicalQuarter R a b u x)+‖x-p‖^2

def curvatureFactor (R a b d : ℝ) := (3*gramFactor R a b+|d*(a/(R*b))|+|d*(1/R)|)/4

theorem barrier_continuous (R a b : ℝ) (u p : E) : Continuous (rimBarrier R a b u p) :=
    (Real.continuous_sqrt.comp (quarter_continuous.comp (plane_smooth R a b u).continuous)).add
      ((continuous_id.sub continuous_const).norm.pow 2)

theorem barrier_smooth {R a b : ℝ} (u p x : E) (h : planeCoord R a b u x∈slitPlane) :
    ContDiffAt ℝ 2 (rimBarrier R a b u p) x :=
    ((quarter_smooth h).sqrt (quarter_positive h).ne').add
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt

theorem barrier_trace_negative {R a b : ℝ} (rp : 0<R) (bp : 0<b) (bsq : b^2=1-a^2)
    (e : OrthonormalBasis ι ℝ E) (u p x : E) (hu : ‖u‖=1) (inSlit : planeCoord R a b u x∈slitPlane)
    (small : gramFactor R a b*‖planeCoord R a b u x‖≤1/4)
    (r1 : rootRadius (planeCoord R a b u x)≤1)
    (c₁ : curvatureFactor R a b (Fintype.card ι)*rootRadius (planeCoord R a b u x)^4≤1/256)
    (c₂ : 8*(Fintype.card ι:ℝ)*rootRadius (planeCoord R a b u x)^6≤1/256) :
    Δ (rimBarrier R a b u p) x <0 := by
  let d : ℝ := Fintype.card ι
  let f := physicalQuarter R a b u
  let z := planeCoord R a b u x
  let r := rootRadius z
  let S := tangentGrad R a b u x
  let T := normalGrad R x
  let K := gramFactor R a b
  let w := dpower (1/4) z
  let v := ddpower (1/4) z
  let c : ℂ := (a/(R*b):ℝ)+(1/R:ℝ)*I
  let G := ∑ i,(deriv (fun t : ℝ => f (x+t • e i)) 0)^2
  let M := |d*(a/(R*b))|+|d*(1/R)|
  have nz : z≠0 := slitPlane_ne_zero inSlit
  have rpos : 0<r := Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _
  have fp : 0<f x := quarter_positive inSlit
  have fc : ContDiffAt ℝ 2 f x := quarter_smooth inSlit
  obtain ⟨g,hess⟩ := quarter_traces rp u x e inSlit
  obtain ⟨ss,st,tt⟩ := gram_errors rp bp bsq u x hu
  have coer := gram_coercive w.re w.im _ _ _ _ ss st tt small
  have grad : ‖w‖^2/2≤G := by
    change _≤∑ i,(deriv (fun t : ℝ => f (x+t • e i)) 0)^2
    rw [g]
    simpa only [Complex.sq_norm,Complex.normSq_apply,←sq] using coer
  have absL := conformal_trace_bound v.re v.im w.re w.im (inner ℝ S S) (inner ℝ S T)
    (inner ℝ T T) (d*(a/(R*b))) (d*(1/R)) (K*‖z‖) ‖v‖ ‖w‖ ss st tt
    (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have lap : Δ f x ≤ 4*‖v‖*(K*r^4)+‖w‖*M := by
    have formula : Δ f x=v.re*(inner ℝ S S-inner ℝ T T)-2*v.im*inner ℝ S T+
        w.re*(d*(a/(R*b)))-w.im*(d*(1/R)) := by
      rw [hess]
      change _+d*(w*c).re=_
      simp only [c,Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,Complex.I_re,Complex.add_im,mul_zero,mul_one,zero_mul,add_zero,sub_zero,zero_add]
      ring
    rw [formula,show r^4=‖z‖ from radius_four z]
    exact (le_abs_self _).trans absL
  obtain ⟨wn,vn⟩ := scaled_power_norms nz
  obtain ⟨L,G₀⟩ := physical_scale_bounds rpos vn wn lap grad
  have A : (3*K+M)/4=curvatureFactor R a b d := by dsimp [curvatureFactor,M,K];ring
  rw [A] at L
  have negative := strict_root_trace fp r1 (quarter_bounds z).2 (show 0≤d by dsimp [d];positivity) L G₀ c₁ c₂
  have sqrtId := sqrt_trace fc fp e
  have squareSmooth : ContDiff ℝ 2 (fun y : E => ‖y-p‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  change Δ ((fun y => √(f y))+(fun y : E => ‖y-p‖^2)) x<0
  rw [(fc.sqrt fp.ne').laplacian_add squareSmooth.contDiffAt,squared_laplacian p x e]
  change Δ (fun y => √(f y)) x+2*d<0
  apply neg_of_mul_neg_right (a:=4*f x*√(f x)) _ (by positivity)
  calc _ = 2*f x*(Δ f x)-G+8*d*(f x*√(f x)) := by rw [mul_add,sqrtId];dsimp only [G];ring
       _ < _ := negative

end HallRim
