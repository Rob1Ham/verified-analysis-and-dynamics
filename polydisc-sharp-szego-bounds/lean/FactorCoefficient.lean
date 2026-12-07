import FaceProjection
import RatioIntervals

noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace PolydiscSurface

def degree {n:ℕ} (a:J n) : ℝ := ∑ i,((a i:ℝ)+1)
def productWeight {n:ℕ} (a:J n) : ℝ := ∏i,((a i:ℝ)+1)

theorem degree_pos {n:ℕ} (hn:0<n) (a:J n) : 0<degree a := by
  have : Nonempty (Fin n):=Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _=>by positivity : ∀i∈(Finset.univ:Finset (Fin n)),0<(a i:ℝ)+1) Finset.univ_nonempty

theorem weight_pos {n:ℕ} (a:J n):0<productWeight a := Finset.prod_pos (fun _ _=>by positivity)

theorem coefficient_formula {n:ℕ} (h:Fin n) (a k:J n) :
    faceCoefficient h a k =
    (((a h:ℝ)+1)*productWeight k/(degree k*productWeight a):ℝ) := by
  have pos:=degree_pos (Nat.zero_lt_of_lt h.isLt) k
  have pa:=weight_pos a;have pk:=weight_pos k
  unfold faceCoefficient
  rw [←Complex.ofReal_div]
  apply congrArg Complex.ofReal
  change (2*Real.pi^n*((a h:ℝ)+1)/productWeight a)/(2*Real.pi^n*degree k/productWeight k)=_
  field_simp [Real.pi_pos.ne',pos.ne',pa.ne',pk.ne']

theorem degree_append {m n:ℕ} (a:J m) (b:J n) : degree (Fin.append a b)=degree a+degree b := by
  unfold degree
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem product_append {m n:ℕ} (a:J m) (b:J n) : productWeight (Fin.append a b)=productWeight a*productWeight b := by
  unfold productWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem factor_coefficient {d:ℕ} (h:Fin 2) (a k:J 2) (A K:J d) :
    faceCoefficient (Fin.castAdd d h) (Fin.append a A) (Fin.append k K) =
      ((degree k/degree (Fin.append k K):ℝ):ℂ)*faceCoefficient h a k*
        ∏ l:Fin d,(((K l:ℝ)+1)/((A l:ℝ)+1):ℝ) := by
  simp only [coefficient_formula,degree_append,product_append,Fin.append_left]
  push_cast
  rw [Finset.prod_div_distrib]
  have ek:((degree k:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (degree_pos (by norm_num) k).ne'
  have et:((degree k:ℂ)+(degree K:ℂ))≠0:=by
    rw [←Complex.ofReal_add,←degree_append]
    exact Complex.ofReal_ne_zero.mpr (degree_pos (by omega) _).ne'
  have w1:((productWeight a:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (weight_pos a).ne'
  have w2:((productWeight A:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (weight_pos A).ne'
  have each(x:J d):(∏ l,((x l:ℂ)+1))=((productWeight x:ℝ):ℂ) := by simp [productWeight]
  rw [each K,each A]
  field_simp [ek,et,w1,w2]

theorem ratio_in_coordinates {d:ℕ} (k:J 2) (K:J d) :
    PolydiscAngular.ratio (fun i:Fin (d+2)=>Fin.append k K (Fin.cast (Nat.add_comm d 2) i)) =
      degree k/degree (Fin.append k K) := by
  let e:Fin (d+2) ≃ Fin (2+d) := finCongr (Nat.add_comm d 2)
  let j (i:Fin (d+2)):=Fin.append k K (e i)
  have den : (PolydiscAngular.denominator j:ℝ)=degree (Fin.append k K) := by
    unfold PolydiscAngular.denominator degree
    push_cast
    exact e.sum_comp (fun l=>((Fin.append k K l:ℕ):ℝ)+1)
  have first (i:Fin 2):e (Fin.castLE (show 2≤d+2 by omega) i)=Fin.castAdd d i := Fin.ext rfl
  have zero:j 0=k 0 := by
    change Fin.append k K (e (Fin.castLE (show 2≤d+2 by omega) (0:Fin 2)))=_
    rw [first,Fin.append_left]
  have one:j 1=k 1 := by
    change Fin.append k K (e (Fin.castLE (show 2≤d+2 by omega) (1:Fin 2)))=_
    rw [first,Fin.append_left]
  change PolydiscAngular.ratio j=_
  rw [PolydiscAngular.ratio,den,PolydiscAngular.numerator_formula,zero,one]
  simp [degree,Fin.sum_univ_two]
end PolydiscSurface
