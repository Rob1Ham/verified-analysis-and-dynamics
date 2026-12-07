import AllFacePairs
set_option maxHeartbeats 900000
noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments CauchyLp PolydiscProduct PolydiscKernel HardyDensity
variable {I:Type*}{n d:ℕ}

def rawMixed (s:Finset I)(c:I→ℂ)(a b:I→J n)(z:Fin n→ℂ):ℂ:=
  ∑i∈s,c i*mixed (a i) (b i) z

theorem raw_mixed_meas (s:Finset I)(c:I→ℂ)(a b:I→J n):
    Measurable (rawMixed s c a b) := by unfold rawMixed mixed monomial;fun_prop

theorem raw_on_face (s:Finset I)(c:I→ℂ)(a b:I→J n)(h:Fin n):
    faceRaw s c h a b=ᵐ[face h] rawMixed s c a b := by
  have good(i:I):faceData h (a i) (b i)=ᵐ[face h] mixed (a i) (b i):=by simpa only [ite_true] using data_faces h h (a i) (b i)
  filter_upwards [s.eventually_all.mpr (fun i _=>good i)] with z hz
  unfold faceRaw rawMixed;apply Finset.sum_congr rfl;intro i hi;rw [hz i hi]

theorem face_le_surface (h:Fin n):face h≤surface n := by
  unfold surface
  exact Finset.single_le_sum (f:=face) (fun _ _=>Measure.le_iff.mpr (fun _ _=>by simp)) (Finset.mem_univ h)

theorem surface_norm_from_faces {p:ℝ}(hp:0<p){g:(Fin n→ℂ)→ℂ}(mg:Measurable g)(C:ℝ≥0∞)
    (bounds:∀h:Fin n,eLpNorm g (ENNReal.ofReal p) (face h)≤C):
    eLpNorm g (ENNReal.ofReal p) (surface n) ≤ (n:ℝ≥0∞)^(1/p)*C := by
  have eq:eLpNorm g (ENNReal.ofReal p) (surface n)^p=∑h:Fin n,eLpNorm g (ENNReal.ofReal p) (face h)^p:=by
    simp_rw [exponent_power mg hp]
    exact lintegral_finsetSum_measure _ _ _
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun h _=>ENNReal.rpow_le_rpow (bounds h) hp.le)
  rw [←eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have root:=ENNReal.rpow_le_rpow sum (one_div_nonneg.mpr hp.le)
  rw [←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
      ←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at root
  exact root

def globalCost (d:ℕ)(p:ℝ):ℝ≥0∞:=((2+(d+1):ℕ):ℝ≥0∞)^(1/p)*(((2+(d+1):ℕ):ℝ≥0∞)*pairCost p d)

def sumProjected (s:Finset I)(c:I→ℂ)(a b:I→J n):(Fin n→ℂ)→ℂ:=∑ h:Fin n,projectedPoly s c h a b
def sumInput (s:Finset I)(c:I→ℂ)(a b:I→J n):L2 n:=∑h:Fin n,orthogonalInput s c h a b

theorem sum_face_bounds {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](F:Fin n→(Fin n→ℂ)→ℂ)
    (meas:∀h,Measurable (F h))(C:ℝ≥0∞)
    (bound:∀h t,eLpNorm (F h) (ENNReal.ofReal p) (face t)≤C):
    eLpNorm (∑h,F h) (ENNReal.ofReal p) (surface n) ≤ (n:ℝ≥0∞)^(1/p)*((n:ℝ≥0∞)*C) := by
  have tbound(t:Fin n):eLpNorm (∑h,F h) (ENNReal.ofReal p) (face t)≤(n:ℝ≥0∞)*C := by
    apply (eLpNorm_sum_le (μ:=face t) (s:=Finset.univ) (f:=F) (Fact.out:1≤ENNReal.ofReal p)).trans
    have rhs:=Finset.sum_le_sum (s:=Finset.univ) (fun h _=>bound h t)
    rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at rhs
  exact surface_norm_from_faces (n:=n) (g:=∑h,F h) (zero_lt_one.trans hp)
    (by simpa only [←Finset.sum_apply] using (Finset.univ.measurable_sum (fun h _=>meas h))) _ tbound

theorem surface_polynomial_bound {p:ℝ}(hp:1<p)[Fact (1≤ENNReal.ofReal p)](s:Finset I)(c:I→ℂ)
    (a b:I→J (2+(d+1))):
    eLpNorm (sumProjected s c a b) (ENNReal.ofReal p) (surface (2+(d+1))) ≤
      globalCost d p*eLpNorm (rawMixed s c a b) (ENNReal.ofReal p) (surface (2+(d+1))) := by
  let n:=2+(d+1)
  let P:=ENNReal.ofReal p
  let W:=eLpNorm (rawMixed s c a b) P (surface n)
  have meas(h:Fin n):Measurable (projectedPoly s c h a b):=physical_poly_meas s (fun i=>a i-b i) (fun i=>c i*faceAmplitude h (a i) (b i))
  have one(h t:Fin n):eLpNorm (projectedPoly s c h a b) P (face t) ≤ pairCost p d*W:=by
    have first:=any_face_to_face (d:=d) hp s c h t a b
    rw [eLpNorm_congr_ae (raw_on_face s c a b h)] at first
    exact first.trans (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure (p:=P) (rawMixed s c a b) (face_le_surface h)) zero_le)
  have full:=sum_face_bounds (n:=n) hp (fun h=>projectedPoly s c h a b) meas (pairCost p d*W) one
  exact full.trans_eq (by unfold globalCost;change (n:ℝ≥0∞)^(1/p)*((n:ℝ≥0∞)*(pairCost p d*W))=((n:ℝ≥0∞)^(1/p)*((n:ℝ≥0∞)*pairCost p d))*W;ac_rfl)

theorem combined_projection_rep (s:Finset I)(c:I→ℂ)(a b:I→J n):
    ((SzegoSection.hardy n).starProjection (sumInput s c a b): (Fin n→ℂ)→ℂ)=ᵐ[surface n] sumProjected s c a b := by
  unfold sumInput sumProjected
  rw [map_sum]
  apply (Lp.coeFn_finsetSum _ _).trans
  exact eventuallyEq_sum (s:=Finset.univ) (fun h _=>projection_rep s c h a b)

theorem combined_input_rep (s:Finset I)(c:I→ℂ)(a b:I→J n):
    (sumInput s c a b:(Fin n→ℂ)→ℂ)=ᵐ[surface n] rawMixed s c a b := by
  apply (Lp.coeFn_finsetSum _ _).trans
  apply (eventuallyEq_sum (s:=Finset.univ) (fun h _=>input_rep s c h a b)).trans
  change ∀ᵐ z∂(∑ h:Fin n,face h),(∑ h:Fin n,faceRaw s c h a b) z=rawMixed s c a b z
  rw [ae_finsetSum_measure_iff]
  intro k _
  have good(h:Fin n)(i:I):=data_faces h k (a i) (b i)
  filter_upwards [eventually_all.mpr (fun h=>s.eventually_all.mpr (fun i _=>good h i))] with z h
  simp only [Finset.sum_apply,faceRaw,rawMixed]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl;intro i hi;rw [h k i hi,ite_eq_left rfl]
  · intro l _ ne;apply Finset.sum_eq_zero;intro i hi;rw [h l i hi,ite_eq_right ne,mul_zero]
  · simp

end PolydiscSurface
