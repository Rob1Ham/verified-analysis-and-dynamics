import FaceComparison
import AngularFaces
import PairFaceChart
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscAngular CauchyLp
variable {I:Type*}

theorem transport_polynomial_norm {m n:ℕ} (e:m=n) (h:Fin n) (P:ℝ≥0∞) (s:Finset I) (j:I→J n)(c:I→ℂ) :
    eLpNorm (physicalPoly s (fun i k=>j i (Fin.cast e k)) c) P (face (Fin.cast e.symm h))=
      eLpNorm (physicalPoly s j c) P (face h) := by
  subst n
  rfl

theorem physical_angular_comparison {d:ℕ} {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)]
    (h:Fin (2+d)) (s:Finset I) (a:I→J 2)(A:I→J d)(c:I→ℂ) :
    eLpNorm (physicalPoly s (fun i=>Fin.append (a i) (A i))
      (fun i=>((degree (a i)/degree (Fin.append (a i) (A i)):ℝ):ℂ)*c i)) (ENNReal.ofReal p) (face h) ≤
      ENNReal.ofReal (32*exponentLoss p)*eLpNorm (physicalPoly s (fun i=>Fin.append (a i) (A i)) c)
        (ENNReal.ofReal p) (face h) := by
  let e:=Nat.add_comm d 2
  let j(i:I):J (2+d):=Fin.append (a i) (A i)
  have b:=face_ratio_bound hp (Fin.cast e.symm h) s (fun i k=>j i (Fin.cast e k)) c
  dsimp only [j] at b
  simp_rw [ratio_in_coordinates] at b
  rw [transport_polynomial_norm,transport_polynomial_norm] at b
  exact b

theorem append_monomial {d:ℕ} (a:J 2)(A:J d)(z:Fin (2+d)→ℂ) :
    PolydiscMoments.monomial (Fin.append a A) z =
      (PolydiscMoments.monomial A (splitCoords z).1)*(PolydiscMoments.monomial a (splitCoords z).2) := by
  unfold PolydiscMoments.monomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,splitCoords,mul_comm]

theorem append_mixed {d:ℕ} (a b:J 2)(A B:J d)(z:Fin (2+d)→ℂ) :
    mixed (Fin.append a A) (Fin.append b B) z =
      (∏l,BidiscOrthogonality.mixed (A l) (B l) ((splitCoords z).1 l))*mixed a b (splitCoords z).2 := by
  simp only [mixed,append_monomial,map_mul]
  rw [show (∏l,BidiscOrthogonality.mixed (A l) (B l) ((splitCoords z).1 l))=
    PolydiscMoments.monomial A (splitCoords z).1*(starRingEnd ℂ) (PolydiscMoments.monomial B (splitCoords z).1) by
      simp [PolydiscMoments.monomial,BidiscOrthogonality.mixed,Finset.prod_mul_distrib,map_prod]]
  ring
end PolydiscSurface
