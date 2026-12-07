import FaceComparison
import FaceRotation
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments
variable {n:ℕ}
def permute (e:Equiv.Perm (Fin n))(z:Fin n→ℂ) := fun l=>z (e l)

theorem permute_face (e:Equiv.Perm (Fin n))(h:Fin n):
    MeasurePreserving (permute e) (face h) (face (e.symm h)) := by
  have μ:(fun l=>axis h (e l))=axis (e.symm h) := by
    funext l
    simp only [axis,Equiv.apply_eq_iff_eq_symm_apply]
  have pres:=(measurePreserving_piCongrLeft (axis h) e).symm
  rw [μ] at pres
  exact pres

theorem permute_monomial (e:Equiv.Perm (Fin n))(k:J n)(z:Fin n→ℂ):
    monomial (fun l=>k (e l)) (permute e z)=monomial k z :=
  Equiv.prod_comp e (fun l=>z l^k l)

theorem permute_mixed (e:Equiv.Perm (Fin n))(a b:J n)(z:Fin n→ℂ):
    mixed (fun l=>a (e l)) (fun l=>b (e l)) (permute e z)=mixed a b z := by
  simp only [mixed,permute_monomial]

theorem permute_face_data (e:Equiv.Perm (Fin n))(h:Fin n)(a b:J n)(z:Fin n→ℂ):
    faceData (e.symm h) (fun l=>a (e l)) (fun l=>b (e l)) (permute e z)=faceData h a b z := by
  unfold faceData
  rw [permute_mixed]
  simp [permute]

theorem permute_face_amplitude (e:Equiv.Perm (Fin n))(h:Fin n)(a b:J n):
    faceAmplitude (e.symm h) (fun l=>a (e l)) (fun l=>b (e l))=faceAmplitude h a b := by
  have iff:(fun l=>b (e l))≤(fun l=>a (e l)) ↔ b≤a :=
    ⟨fun w l=>by simpa using w (e.symm l),fun w l=>w (e l)⟩
  have D(k:J n):degree (fun l=>k (e l))=degree k := Equiv.sum_comp e (fun l=>(k l:ℝ)+1)
  have W(k:J n):productWeight (fun l=>k (e l))=productWeight k := Equiv.prod_comp e (fun l=>(k l:ℝ)+1)
  unfold faceAmplitude
  by_cases hab:b≤a
  · rw [ite_eq_left (iff.mpr hab),ite_eq_left hab,coefficient_formula,coefficient_formula]
    apply congrArg Complex.ofReal
    change ((a (e (e.symm h)):ℝ)+1)*productWeight (fun l=>(a-b) (e l))/(degree (fun l=>(a-b) (e l))*productWeight (fun l=>a (e l)))=_
    rw [e.apply_symm_apply,W,D,W]
  · rw [ite_eq_right (fun w=>hab (iff.mp w)),ite_eq_right hab]

theorem put_pair_first {α:Type*}[DecidableEq α](x y u v:α)(hxy:x≠y)(huv:u≠v):
    ∃ e:Equiv.Perm α,e x=u ∧ e y=v := by
  let a:=Equiv.swap x u
  have ax:a x=u:=Equiv.swap_apply_left _ _
  have ay:a y≠u:=fun eq=>hxy (a.injective (ax.trans eq.symm))
  let b:=Equiv.swap (a y) v
  refine ⟨a.trans b,?_,?_⟩
  · change b (a x)=_;rw [ax];exact Equiv.swap_apply_of_ne_of_ne ay.symm huv
  · exact Equiv.swap_apply_left _ _
end PolydiscSurface
