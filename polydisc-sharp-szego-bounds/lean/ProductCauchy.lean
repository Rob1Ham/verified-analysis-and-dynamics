import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

noncomputable section
open Set Complex MeasureTheory Metric
open scoped Real
namespace ProductCauchy
set_option maxHeartbeats 500000

abbrev V (n:ℕ) := Fin n→ℂ
def box (n:ℕ) (R:ℝ) : Set (V n) := {v | ∀ i,‖v i‖≤R}
def K {n:ℕ} (z w:V n) : ℂ := ∏ i,(w i-z i)⁻¹
abbrev τ : ℂ := 2*(Real.pi:ℂ)*I

theorem on_torus {n:ℕ} {R:ℝ} (h:0≤R) (θ:Fin n→ℝ) (i:Fin n) :
    ‖torusMap 0 (fun _=>R) θ i‖=R := by
  simp [torusMap,norm_mul,Complex.norm_exp_ofReal_mul_I,Real.norm_of_nonneg h]

theorem integrable {n:ℕ} {F:V n→ℂ} {z:V n} {R:ℝ} (hR:0<R)
    (c:ContinuousOn F (box n R)) (hz:∀ i,‖z i‖<R) :
    TorusIntegrable (fun w=>K z w*F w) 0 (fun _=>R) := by
  let T := torusMap (0:V n) (fun _=>R)
  have cont : Continuous T := by unfold T torusMap;fun_prop
  have cF : ContinuousOn (fun θ=>F (T θ)) (Icc (0:Fin n→ℝ) (fun _=>2*Real.pi)) :=
    c.comp cont.continuousOn (fun θ _ i=>(on_torus hR.le θ i).le)
  have ci (i:Fin n) : Continuous (fun θ=>(T θ i-z i)⁻¹) := by
    apply (show Continuous (fun θ=>T θ i-z i) by fun_prop).inv₀
    intro θ eq
    have e : T θ i=z i := sub_eq_zero.mp eq
    exact (hz i).ne (e.symm ▸ on_torus hR.le θ i)
  exact ((continuous_finsetProd _ (fun i _=>ci i)).continuousOn.mul cF).integrableOn_compact isCompact_Icc

theorem cons_x {n:ℕ} (v:V n) : Differentiable ℂ (fun x:ℂ=>(Fin.cons x v : V (n+1))) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop

theorem cons_v {n:ℕ} (x:ℂ) : Differentiable ℂ (fun v:V n=>(Fin.cons x v : V (n+1))) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop

theorem cons_box {n:ℕ} {x:ℂ} {v:V n} {R:ℝ} (hx:‖x‖≤R) (hv:v∈box n R) : Fin.cons x v∈box (n+1) R := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact hx
  · exact hv j

theorem evaluate {n:ℕ} {F:V n→ℂ} {z:V n} {R:ℝ} (hR:0<R)
    (diff:DifferentiableOn ℂ F (box n R)) (hz:∀ i,‖z i‖<R) :
    torusIntegral (fun w=>K z w*F w) 0 (fun _=>R)=τ^n*F z := by
  induction n with
  | zero =>
    simp [K,Subsingleton.elim (0:V 0) z]
  | succ n ih =>
    let v : V n := fun i=>z i.succ
    have inn : ∀ i,‖v i‖<R := fun i=>hz i.succ
    have dfst : DifferentiableOn ℂ (fun x=>F (Fin.cons x v)) (closedBall (0:ℂ) R) :=
      diff.comp (cons_x v).differentiableOn (fun x hx=>cons_box (by simpa [mem_closedBall] using hx) (fun i=>(inn i).le))
    have id0 : Fin.cons (z 0) v = z := Fin.cons_self_tail z
    have inner {x:ℂ} (xR:‖x‖=R) :
        torusIntegral (fun w:V n=>K z (Fin.cons x w)*F (Fin.cons x w)) 0 (fun _=>R)=
          τ^n*((x-z 0)⁻¹*F (Fin.cons x v)) := by
      have dy : DifferentiableOn ℂ (fun w:V n=>F (Fin.cons x w)) (box n R) :=
        diff.comp (cons_v x).differentiableOn (fun w hw=>cons_box xR.le hw)
      have split (w:V n) : K z (Fin.cons x w)*F (Fin.cons x w)=(x-z 0)⁻¹*(K v w*F (Fin.cons x w)) := by
        unfold K v
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        ring
      simp_rw [split]
      rw [torusIntegral_const_mul,ih dy inn]
      ring
    rw [torusIntegral_succ (integrable hR diff.continuousOn hz)]
    change circleIntegral (fun x:ℂ=>torusIntegral (fun w:V n=>K z (Fin.cons x w)*F (Fin.cons x w)) 0 (fun _=>R)) 0 R = _
    have changeInner := circleIntegral.integral_congr (c:=(0:ℂ)) (R:=R)
      (f:=fun x:ℂ=>torusIntegral (fun w:V n=>K z (Fin.cons x w)*F (Fin.cons x w)) 0 (fun _=>R))
      (g:=fun x:ℂ=>τ^n*((x-z 0)⁻¹*F (Fin.cons x v))) hR.le (fun x hx=>inner (x:=x) (by simpa [mem_sphere] using hx))
    rw [changeInner,circleIntegral.integral_const_mul]
    have cauchy := dfst.circleIntegral_sub_inv_smul (show z 0∈ball 0 R by simpa [mem_ball_zero_iff] using hz 0)
    simp only [smul_eq_mul,id0] at cauchy
    rw [cauchy,pow_succ]
    ring

end ProductCauchy
