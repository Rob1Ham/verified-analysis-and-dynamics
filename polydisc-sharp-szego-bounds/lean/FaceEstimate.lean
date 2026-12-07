import PairPolynomial
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments CauchyLp PolydiscProduct HardyDensity PolydiscKernel
variable {I:Type*}{d n:ℕ}

def projectedPoly (s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n) :=
  physicalPoly s (fun i=>a i-b i) (fun i=>c i*faceAmplitude h (a i) (b i))

def orthogonalInput (s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n) : L2 n :=
  ∑i∈s,c i • faceInput 2 h (a i) (b i)

theorem projection_rep (s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n):
    ((SzegoSection.hardy n).starProjection (orthogonalInput s c h a b): (Fin n→ℂ)→ℂ)=ᵐ[surface n]
      projectedPoly s c h a b := by
  simp only [orthogonalInput,map_sum,map_smul,projected_face_as_mode,smul_smul]
  let v(i:I):=(c i*faceAmplitude h (a i) (b i)) • mode (a i-b i)
  have rep(i:I): (v i:(Fin n→ℂ)→ℂ)=ᵐ[surface n] (fun z=>(c i*faceAmplitude h (a i) (b i))*monomial (a i-b i) z) := by
    apply (Lp.coeFn_smul _ _).trans
    filter_upwards [mode_ae (a i-b i)] with z hz
    change (c i*faceAmplitude h (a i) (b i))*mode (a i-b i) z=_
    rw [hz];rfl
  refine (Lp.coeFn_finsetSum s v).trans ?_
  filter_upwards [eventuallyEq_sum (s:=s) (fun i _=>rep i)] with z hz
  simpa only [Finset.sum_apply,projectedPoly,physicalPoly] using hz

theorem input_rep (s:Finset I)(c:I→ℂ)(h:Fin n)(a b:I→J n):
    (orthogonalInput s c h a b:(Fin n→ℂ)→ℂ)=ᵐ[surface n] faceRaw s c h a b := by
  refine (Lp.coeFn_finsetSum s (fun i=>c i • faceInput 2 h (a i) (b i))).trans ?_
  have rep(i:I):((c i • faceInput 2 h (a i) (b i):L2 n): (Fin n→ℂ)→ℂ)=ᵐ[surface n] (fun z=>c i*faceData h (a i) (b i) z):=by
    apply (Lp.coeFn_smul _ _).trans
    filter_upwards [(data_mem 2 h (a i) (b i)).coeFn_toLp] with z hz
    change faceInput 2 h (a i) (b i) z=_ at hz
    change c i*faceInput 2 h (a i) (b i) z=_
    rw [hz]
  filter_upwards [eventuallyEq_sum (s:=s) (fun i _=>rep i)] with z hz
  simpa only [Finset.sum_apply,faceRaw] using hz

def pairCost (p:ℝ)(d:ℕ):ℝ≥0∞ :=
  ENNReal.ofReal (32*exponentLoss p)*
    (ENNReal.ofReal (16384*(max p (p/(p-1)))^2)*(ENNReal.ofReal (4*(p+p/(p-1))))^(d+1))

theorem paired_face_estimate {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](s:Finset I)(c:I→ℂ)(h t:Fin 2)
    (a b:I→J 2)(A B:I→J (d+1)):
    eLpNorm (projectedPoly s c (Fin.castAdd (d+1) h) (fun i=>Fin.append (a i) (A i)) (fun i=>Fin.append (b i) (B i)))
      (ENNReal.ofReal p) (face (Fin.castAdd (d+1) t)) ≤
    pairCost p d * eLpNorm (faceRaw s c (Fin.castAdd (d+1) h) (fun i=>Fin.append (a i) (A i)) (fun i=>Fin.append (b i) (B i)))
      (ENNReal.ofReal p) (face (Fin.castAdd (d+1) h)) := by
  let D(i:I):=c i*productCoefficient h (a i) (b i) (A i) (B i)
  let h':=Fin.castAdd (d+1) h
  let t':=Fin.castAdd (d+1) t
  let P:=ENNReal.ofReal p
  have compare:=physical_angular_comparison hp t' s (fun i=>a i-b i) (fun i=>A i-B i) D
  have eq(i:I):c i*faceAmplitude h' (Fin.append (a i) (A i)) (Fin.append (b i) (B i)) =
    ((degree (a i-b i)/degree (Fin.append (a i-b i) (A i-B i)):ℝ):ℂ)*D i := by
    rw [full_face_coefficient,ratio_in_coordinates]
    unfold D productCoefficient
    ring
  dsimp only [projectedPoly]
  dsimp only [h'] at eq
  simp_rw [eq,append_difference]
  apply compare.trans
  have out:=split_face_eLpNorm (P:=P) t (output_meas s c h a b A B)
  rw [output_split] at out
  have inp:=split_face_eLpNorm (P:=P) h (input_meas s c h a b A B)
  rw [input_split] at inp
  have mix:=mixed_product_bound hp s c h a b A B
  rw [measure_face_input (zero_lt_one.trans hp) s c h a b A B,←inp] at mix
  have subset:=eLpNorm_mono_measure (p:=P) (outputProduct s c h a b A B) (individual_le_pair (d+1) t)
  have bound:=out.le.trans (subset.trans mix)
  exact (mul_le_mul_of_nonneg_left bound zero_le).trans_eq (mul_assoc _ _ _).symm
end PolydiscSurface
