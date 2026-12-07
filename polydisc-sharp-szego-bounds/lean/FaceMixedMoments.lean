import BergmanModes
import SzegoSection

noncomputable section
open Set MeasureTheory Filter Complex Function Metric Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity ProductCauchy
variable {n : ℕ}
abbrev J (n:ℕ):=Fin n→ℕ

def mixed (a b:J n) (z:V n) := monomial a z*conj (monomial b z)
def faceData (i:Fin n) (a b:J n) (z:V n) := if ‖z i‖=1 then mixed a b z else 0

theorem data_meas (i:Fin n) (a b:J n) : Measurable (faceData i a b) := by
  unfold faceData mixed monomial
  apply Measurable.ite (isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const).measurableSet
  · fun_prop
  · fun_prop

theorem mixed_bound (a b:J n) {z:V n} (h:∀j,‖z j‖≤1) : ‖mixed a b z‖≤1 := by
  rw [mixed,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (poly_bound h b)).trans (poly_bound h a)

theorem data_faces (i h:Fin n) (a b:J n) :
    faceData i a b=ᵐ[face h] (fun z=>if i=h then mixed a b z else 0) := by
  filter_upwards [face_support h i] with z hz
  by_cases e:i=h
  · simpa only [faceData,ite_eq_left e,ite_true] using (ite_eq_left (show ‖z i‖=1 from by simpa only [e,ite_true] using hz) : (if ‖z i‖=1 then mixed a b z else 0)=_)
  · have strict:‖z i‖<1:=by simpa only [ite_eq_right e] using hz
    simp [faceData,e,strict.ne]

theorem data_mem (P:ℝ≥0∞) (i:Fin n) (a b:J n) : MemLp (faceData i a b) P (surface n) := by
  apply MemLp.of_bound (data_meas i a b).aestronglyMeasurable 1
  filter_upwards [surface_support n] with z hz
  unfold faceData;split_ifs
  · exact mixed_bound a b hz
  · simp

def faceInput (P:ℝ≥0∞) (i:Fin n) (a b:J n) : Lp ℂ P (surface n) := (data_mem P i a b).toLp _

def faceMass (i:Fin n) (a:J n) : ℝ := 2*Real.pi^n*((a i:ℝ)+1)/(∏ j,((a j:ℝ)+1))

theorem face_mixed (i:Fin n) (a b:J n) : (∫ z,mixed a b z ∂face i)=if a=b then (faceMass i a:ℂ) else 0 := by
  classical
  split_ifs with h
  · subst b
    have eq(z:V n):mixed a a z=((‖monomial a z‖^2:ℝ):ℂ):=by simpa only [mixed,Complex.ofReal_pow] using Complex.mul_conj' (monomial a z)
    simp_rw [eq];rw [integral_complex_ofReal,face_squared];rfl
  obtain ⟨l,hl⟩:=Function.ne_iff.mp h
  have factor(z:V n):mixed a b z=∏ k,BidiscOrthogonality.mixed (a k) (b k) (z k) := by
    simp [mixed,monomial,BidiscOrthogonality.mixed,map_prod,Finset.prod_mul_distrib]
  simp_rw [factor]
  rw [face,integral_fintype_prod_eq_prod (fun k=>BidiscOrthogonality.mixed (a k) (b k))]
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  by_cases e:l=i
  · rw [axis,ite_eq_left e,circle,integral_map (by fun_prop) (PolydiscBergman.mixed_cont _ _).aestronglyMeasurable]
    exact BidiscOrthogonality.arc_zero hl
  · simp only [axis,ite_eq_right e,disk]
    exact BidiscOrthogonality.disc_zero hl

theorem mode_pairing (i:Fin n) (a b k:J n) :
    ⟪mode k,faceInput 2 i a b⟫_ℂ = if a=b+k then (faceMass i a:ℂ) else 0 := by
  let g(z:V n):=faceData i a b z * conj (monomial k z)
  rw [MeasureTheory.L2.inner_def]
  have rep:(fun z=>⟪mode k z,faceInput 2 i a b z⟫_ℂ)=ᵐ[surface n]g:=by
    filter_upwards [mode_ae k,(data_mem 2 i a b).coeFn_toLp] with z h1 h2
    change faceInput 2 i a b z=_ at h2
    rw [h1,h2];rfl
  rw [integral_congr_ae rep]
  have mg:Measurable g:=(data_meas i a b).mul (continuous_conj.measurable.comp (show Continuous (monomial k) by unfold monomial;fun_prop).measurable)
  have good(h:Fin n):∀ᵐ z∂face h,∀l,‖z l‖≤1 := by
    refine eventually_all.mpr (fun l=>?_);filter_upwards [face_support h l] with z hz
    by_cases eq:l=h
    · exact (show ‖z l‖=1 from by simpa [eq] using hz).le
    · exact (show ‖z l‖<1 from by simpa [eq] using hz).le
  have gi(h:Fin n):Integrable g (face h):=by
    apply Integrable.of_bound mg.aestronglyMeasurable 1
    filter_upwards [good h,data_faces i h a b] with z hz hv
    unfold g;rw [hv,norm_mul,RCLike.norm_conj]
    split_ifs
    · exact (mul_le_of_le_one_right (norm_nonneg _) (poly_bound hz k)).trans (mixed_bound a b hz)
    · simp
  rw [surface,integral_finsetSum_measure (fun h _=>gi h),Finset.sum_eq_single i]
  · have eq:g=ᵐ[face i] mixed a (b+k):=by
      filter_upwards [data_faces i i a b] with z h
      dsimp only [g];rw [h,ite_eq_left rfl]
      simp [mixed,monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib,map_mul,mul_assoc]
    rw [integral_congr_ae eq,face_mixed]
  · intro h _ hi
    apply integral_eq_zero_of_ae
    filter_upwards [data_faces i h a b] with z h
    dsimp only [g];rw [h,ite_eq_right hi.symm,zero_mul];rfl
  · simp
end PolydiscSurface
