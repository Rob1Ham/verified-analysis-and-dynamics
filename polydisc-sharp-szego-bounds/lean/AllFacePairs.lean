import CoordinateReindex
import FaceEstimate
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments CauchyLp PolydiscProduct
variable {I:Type*}{d n:ℕ}
def relabel (e:Equiv.Perm (Fin n))(a:I→J n) (i:I)(l:Fin n):=a i (e l)

theorem relabel_output (e:Equiv.Perm (Fin n))(s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n):
    projectedPoly s c (e.symm h) (relabel e a) (relabel e b) ∘ permute e=projectedPoly s c h a b := by
  funext z
  unfold Function.comp projectedPoly physicalPoly
  apply Finset.sum_congr rfl;intro i _
  dsimp only
  rw [show faceAmplitude (e.symm h) (relabel e a i) (relabel e b i)=faceAmplitude h (a i) (b i) from permute_face_amplitude e h _ _]
  rw [show monomial (relabel e a i-relabel e b i) (permute e z)=monomial (a i-b i) z from permute_monomial e (a i-b i) z]

theorem relabel_input (e:Equiv.Perm (Fin n))(s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n):
    faceRaw s c (e.symm h) (relabel e a) (relabel e b) ∘ permute e=faceRaw s c h a b := by
  funext z
  unfold Function.comp faceRaw
  apply Finset.sum_congr rfl;intro i _
  rw [show faceData (e.symm h) (relabel e a i) (relabel e b i) (permute e z)=faceData h (a i) (b i) z from permute_face_data e h _ _ z]

theorem face_raw_meas (s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n):Measurable (faceRaw s c h a b) :=
  s.measurable_fun_sum (fun i _=>measurable_const.mul (data_meas h (a i) (b i)))

theorem restore_coordinates {m:ℕ}(a:J (2+m)):
    Fin.append (fun i=>a (Fin.castAdd m i)) (fun i=>a (Fin.natAdd 2 i))=a :=
  funext (Fin.addCases (fun i=>by rw [Fin.append_left]) (fun i=>by rw [Fin.append_right]))

theorem choose_positions {m:ℕ}(h t:Fin (2+m)):
    ∃(e:Equiv.Perm (Fin (2+m)))(k:Fin 2),
       e.symm h=Fin.castAdd m (0:Fin 2) ∧ e.symm t=Fin.castAdd m k := by
  let u:=Fin.castAdd m (0:Fin 2)
  let v:=Fin.castAdd m (1:Fin 2)
  by_cases same:h=t
  · subst t
    let e:=Equiv.swap u h
    have hx:u=e.symm h:=e.eq_symm_apply.mpr (Equiv.swap_apply_left _ _)
    exact ⟨e,0,hx.symm,hx.symm⟩
  · have uv:u≠v:=fun eq=>by have :=congrArg Fin.val eq; change 0=1 at this;omega
    obtain ⟨e,eh,et⟩:=put_pair_first u v h t uv same
    exact ⟨e,1,(e.eq_symm_apply.mpr eh).symm,(e.eq_symm_apply.mpr et).symm⟩

theorem any_face_to_face {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](s:Finset I)(c:I→ℂ)
    (h t:Fin (2+(d+1)))(a b:I→J (2+(d+1))):
    eLpNorm (projectedPoly s c h a b) (ENNReal.ofReal p) (face t) ≤
    pairCost p d * eLpNorm (faceRaw s c h a b) (ENNReal.ofReal p) (face h) := by
  obtain ⟨e,k,eh,et⟩:=choose_positions h t
  let R:=relabel e a
  let T:=relabel e b
  have bound:=paired_face_estimate hp s c (d:=d) 0 k
    (fun i l=>R i (Fin.castAdd (d+1) l)) (fun i l=>T i (Fin.castAdd (d+1) l))
    (fun i l=>R i (Fin.natAdd 2 l)) (fun i l=>T i (Fin.natAdd 2 l))
  simp_rw [restore_coordinates] at bound
  rw [←eh,←et] at bound
  have inp:=eLpNorm_comp_measurePreserving (p:=ENNReal.ofReal p) (face_raw_meas s c (e.symm h) R T).aestronglyMeasurable (permute_face e h)
  have out:=eLpNorm_comp_measurePreserving (p:=ENNReal.ofReal p) (physical_poly_meas s (fun i=>R i-T i) (fun i=>c i*faceAmplitude (e.symm h) (R i) (T i))).aestronglyMeasurable (permute_face e t)
  change eLpNorm (projectedPoly s c (e.symm h) R T ∘ permute e) _ _=eLpNorm (projectedPoly s c (e.symm h) R T) _ _ at out
  change eLpNorm (faceRaw s c (e.symm h) R T ∘ permute e) _ _=eLpNorm (faceRaw s c (e.symm h) R T) _ _ at inp
  rw [relabel_output] at out
  rw [relabel_input] at inp
  rwa [←out,←inp] at bound
end PolydiscSurface
