import RimPower
import SqrtJet
import RimSum
import StrictComparison
noncomputable section
open Real Complex InnerProductSpace Filter
open scoped Topology RealInnerProductSpace Laplacian
namespace HallRim
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

theorem sqrt_trace {f : E → ℝ} {x : E} (smooth : ContDiffAt ℝ 2 f x) (pos : 0<f x)
    (e : OrthonormalBasis ι ℝ E) :
    4*f x*√(f x)*(Δ (fun y => √(f y)) x)=2*f x*(Δ f x)-
      ∑ i,(deriv (fun t : ℝ => f (x+t • e i)) 0)^2 := by
  let p := fun (i : ι) (t : ℝ) => x+t • e i
  have at0 (i) : p i 0=x := by simp [p]
  have ps (i) : ContDiff ℝ 2 (p i) := by dsimp [p];fun_prop
  have fs (i) : ContDiffAt ℝ 2 (fun t => f (p i t)) 0 :=
    (show ContDiffAt ℝ 2 f (p i 0) by simpa [at0] using smooth).comp 0 (ps i).contDiffAt
  have sqs := smooth.sqrt pos.ne'
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←line_second sqs,←line_second smooth]
  simpa [p] using sqrt_second (fs i) (show 0<f (p i 0) by simpa [at0] using pos)

theorem quarter_traces {R a b : ℝ} (rp : 0<R) (u x : E) (e : OrthonormalBasis ι ℝ E)
    (inSlit : planeCoord R a b u x∈slitPlane) :
    let f := physicalQuarter R a b u
    let z := planeCoord R a b u x
    let S := tangentGrad R a b u x
    let T := normalGrad R x
    let w := dpower (1/4) z
    let v := ddpower (1/4) z
    let c : ℂ := (a/(R*b):ℝ)+(1/R:ℝ)*I
    (∑ i,(deriv (fun t : ℝ => f (x+t • e i)) 0)^2)=
       w.re^2*inner ℝ S S-2*w.re*w.im*inner ℝ S T+w.im^2*inner ℝ T T ∧
    Δ f x=v.re*(inner ℝ S S-inner ℝ T T)-2*v.im*inner ℝ S T+(Fintype.card ι:ℝ)*(w*c).re := by
  dsimp only
  constructor
  · rw [←gradient_trace e]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ => z^2) (quarter_line rp u x (e i) inSlit).1)
  · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,←hessian_trace e]
    apply Finset.sum_congr rfl
    intro i _
    rw [←line_second (quarter_smooth inSlit)]
    simpa [e.norm_eq_one i,planeDirectional,normalPair] using (quarter_line rp u x (e i) inSlit).2

end HallRim
