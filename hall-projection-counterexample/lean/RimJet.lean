import RimCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Complex Real InnerProductSpace Set Filter
open scoped Topology RealInnerProductSpace
namespace HallRim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem complex_chain {h : ℂ → ℂ} {q : ℝ → ℂ} {a b : ℂ} {r : ℝ}
    (H : HasDerivAt h a (q r)) (Q : HasDerivAt q b r) :
    HasDerivAt (fun t => h (q t)) (a*b) r := by
  simpa [Function.comp_def] using! H.complexToReal_fderiv.comp_hasDerivAt r Q

theorem complex_real_jet {h h' : ℂ → ℂ} {h'' : ℂ} {q q' : ℝ → ℂ} {q'' : ℂ}
    {U : Set ℂ} (op : IsOpen U) (at0 : q 0∈U)
    (H : ∀ z∈U,HasDerivAt h (h' z) z) (D : HasDerivAt h' h'' (q 0))
    (Q : ∀ r,HasDerivAt q (q' r) r) (DD : HasDerivAt q' q'' 0) :
    deriv (fun t => (h (q t)).re) 0=(h' (q 0)*q' 0).re ∧
    deriv (deriv (fun t => (h (q t)).re)) 0=(h''*(q' 0)^2+h' (q 0)*q'').re := by
  have first (t) (ht : q t∈U) : deriv (fun r => (h (q r)).re) t=(h' (q t)*q' t).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (complex_chain (H _ ht) (Q t))).deriv
  refine ⟨first 0 at0,?_⟩
  have eq : deriv (fun t => (h (q t)).re) =ᶠ[𝓝 (0:ℝ)] fun t => (h' (q t)*q' t).re := by
    filter_upwards [(Q 0).continuousAt.tendsto.eventually (op.mem_nhds at0)] with t ht using first t ht
  have d := (complex_chain D (Q 0)).mul DD
  have dre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d
  rw [eq.deriv_eq]
  convert! dre.deriv using 1
  simp only [Complex.reCLM_apply]
  congr 1
  ring

def planeCoord (R a b : ℝ) (u x : E) : ℂ :=
  (tangentCoord R a b u x:ℂ)+(normalCoord R x:ℂ)*I

def planeDirectional (R a b : ℝ) (u x v : E) : ℂ :=
  (inner ℝ (tangentGrad R a b u x) v:ℂ)+(inner ℝ (normalGrad R x) v:ℂ)*I

theorem coordinate_line {R a b : ℝ} (rp : 0<R) (u x v : E) (r : ℝ) :
    HasDerivAt (fun t : ℝ => planeCoord R a b u (x+t • v))
      (planeDirectional R a b u (x+r • v) v) r := by
  let p := fun t : ℝ => x+t • v
  have dp : HasDerivAt p v r := by simpa [p] using ((hasDerivAt_id r).smul_const v).const_add x
  have ds := (tangent_derivative (a:=a) (b:=b) rp u (p r)).comp_hasDerivAt r dp
  have dt := (normal_derivative rp (p r)).comp_hasDerivAt r dp
  exact (ds.ofReal_comp).add (dt.ofReal_comp.mul_const I)

theorem coordinate_second {R a b : ℝ} (u x v : E) :
    HasDerivAt (fun t : ℝ => planeDirectional R a b u (x+t • v) v)
      (((a/(R*b)*‖v‖^2:ℝ):ℂ)+(‖v‖^2/R:ℝ)*I) 0 := by
  have affine (t : ℝ) : inner ℝ (x+t • v) v=inner ℝ x v+t*‖v‖^2 := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have tt (t : ℝ) : inner ℝ (normalGrad R (x+t • v)) v=R⁻¹*(inner ℝ x v+t*‖v‖^2) := by
    rw [normalGrad,real_inner_smul_left,affine]
  have ss (t : ℝ) : inner ℝ (tangentGrad R a b u (x+t • v)) v=
      b⁻¹*(a*(R⁻¹*(inner ℝ x v+t*‖v‖^2))-inner ℝ u v) := by
    rw [tangentGrad,real_inner_smul_left,inner_sub_left,real_inner_smul_left,tt]
  have base := (((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2)).const_add (inner ℝ x v)).const_mul R⁻¹
  have dotT : HasDerivAt (fun t : ℝ => inner ℝ (normalGrad R (x+t • v)) v) (‖v‖^2/R) 0 := by
    simp_rw [tt];convert! base using 1 <;> simp <;> ring
  have dotS : HasDerivAt (fun t : ℝ => inner ℝ (tangentGrad R a b u (x+t • v)) v) (a/(R*b)*‖v‖^2) 0 := by
    simp_rw [ss];convert! ((base.const_mul a).sub_const (inner ℝ u v)).const_mul b⁻¹ using 1 <;> simp <;> ring
  exact dotS.ofReal_comp.add (dotT.ofReal_comp.mul_const I)

end HallRim
