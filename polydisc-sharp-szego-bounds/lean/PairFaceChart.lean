import PhysicalTensors
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open CauchyLp PolydiscProduct PolydiscMoments
local instance (d:ℕ) : IsFiniteMeasure (remainingDisks d) := by unfold remainingDisks;infer_instance
variable {d:ℕ}

def splitCoords (z:Fin (2+d)→ℂ) : (Fin d→ℂ) × BidiscPoint :=
  (fun l=>z (Fin.natAdd 2 l),fun k=>z (Fin.castAdd d k))

theorem split_face (h:Fin 2) :
    MeasurePreserving (splitCoords (d:=d)) (face (Fin.castAdd d h))
      ((remainingDisks d).prod (face h)) := by
  let e:Fin 2 ⊕ Fin d ≃ Fin (2+d):=finSumFinEquiv
  let μ:=axis (Fin.castAdd d h)
  have left:(fun k:Fin 2=>μ (e (.inl k)))=axis h := by
    funext k;simp [μ,e,axis]
  have right:(fun k:Fin d=>μ (e (.inr k)))=(fun _=>disk) := by
    funext k;have ne:Fin.natAdd 2 k≠Fin.castAdd d h:=by
      intro eq
      have := congrArg Fin.val eq
      change 2+k.val=h.val at this
      omega
    simp [μ,e,axis,ne]
  have H:=(measurePreserving_sumPiEquivProdPi (fun l=>μ (e l))).comp (measurePreserving_piCongrLeft μ e).symm
  rw [left,right] at H
  exact Measure.measurePreserving_swap.comp H

theorem split_face_eLpNorm (h:Fin 2) {P:ℝ≥0∞} {f:((Fin d→ℂ)×BidiscPoint)→ℂ} (hf:Measurable f) :
    eLpNorm (f ∘ splitCoords) P (face (Fin.castAdd d h)) =
      eLpNorm f P ((remainingDisks d).prod (face h)) :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (split_face h)

theorem pair_measure (d:ℕ) :
    (remainingDisks d).prod (surface 2) =
      (remainingDisks d).prod (face (0:Fin 2)) + (remainingDisks d).prod (face (1:Fin 2)) := by
  rw [surface,Fin.sum_univ_two,Measure.prod_add]

theorem individual_le_pair (d:ℕ)(h:Fin 2) :
    (remainingDisks d).prod (face h) ≤ (remainingDisks d).prod (surface 2) := by
  rw [pair_measure]
  intro s
  rw [Measure.add_apply]
  fin_cases h
  · exact le_add_of_nonneg_right zero_le
  · exact le_add_of_nonneg_left zero_le

end PolydiscSurface
