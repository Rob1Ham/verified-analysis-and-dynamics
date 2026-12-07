import FactorCoefficient
import FactorModes
noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity ProductCauchy PolydiscBergman CauchyLp

theorem append_order {d:ℕ} (a b:J 2) (A B:J d) :
    Fin.append b B ≤ Fin.append a A ↔ b≤a ∧ B≤A := by
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [Fin.append_left] using h (Fin.castAdd d i),
      fun i=>by simpa only [Fin.append_right] using h (Fin.natAdd 2 i)⟩
  · rintro ⟨h,h'⟩
    exact Fin.addCases (fun i=>by simpa only [Fin.append_left] using h i)
      (fun i=>by simpa only [Fin.append_right] using h' i)

theorem append_difference {d:ℕ} (a b:J 2) (A B:J d) :
    Fin.append a A-Fin.append b B = Fin.append (a-b) (A-B) := by
  funext i;refine Fin.addCases (fun l=>?_) (fun l=>?_) i
  · simp only [Pi.sub_apply,Fin.append_left]
  · simp only [Pi.sub_apply,Fin.append_right]

theorem full_face_coefficient {d:ℕ} (h:Fin 2) (a b:J 2) (A B:J d) :
    faceAmplitude (Fin.castAdd d h) (Fin.append a A) (Fin.append b B) =
    ((PolydiscAngular.ratio (fun i:Fin (d+2)=>Fin.append (a-b) (A-B) (Fin.cast (Nat.add_comm d 2) i)):ℝ):ℂ)*
    (faceAmplitude h a b*∏l:Fin d,diskAmplitude (A l) (B l)) := by
  classical
  rw [ratio_in_coordinates]
  unfold faceAmplitude
  by_cases h1:b≤a
  · by_cases h2:B≤A
    · rw [if_pos ((append_order a b A B).2 ⟨h1,h2⟩),if_pos h1,append_difference,factor_coefficient]
      have rule(l:Fin d):diskAmplitude (A l) (B l)=(((((A-B) l:ℕ):ℝ)+1)/((A l:ℝ)+1):ℝ) := by
        rw [diskAmplitude,if_pos (h2 l)]
        push_cast;rfl
      simp_rw [rule]
      push_cast;ring
    · have hn:¬(b≤a ∧ B≤A):=fun h=>h2 h.2
      obtain ⟨l,hl⟩:∃l,¬B l≤A l:=Classical.not_forall.mp h2
      have zero:(∏l:Fin d,diskAmplitude (A l) (B l))=0:=Finset.prod_eq_zero (Finset.mem_univ l) (by simp [diskAmplitude,hl])
      rw [if_neg (fun hw=>(hn ((append_order a b A B).1 hw))),zero,mul_zero,mul_zero]
  · have hn:¬(b≤a ∧ B≤A):=fun h=>h1 h.1
    rw [if_neg (fun hw=>(hn ((append_order a b A B).1 hw))),if_neg h1,zero_mul,mul_zero]

end PolydiscSurface
