import OrthogonalMonomials
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

noncomputable section
open Set MeasureTheory Metric Complex
open scoped ComplexConjugate ENNReal
namespace PolydiscMoments
set_option maxHeartbeats 800000

def circle : Measure ℂ :=
  (volume.restrict (Ioc (0:ℝ) (2*Real.pi))).map (fun t : ℝ=>Complex.exp ((t:ℂ)*I))
def disk : Measure ℂ := volume.restrict (ball 0 1)

def axis {n : ℕ} (h i : Fin n) : Measure ℂ := if i=h then circle else disk
def face {n : ℕ} (h : Fin n) : Measure (Fin n → ℂ) := Measure.pi (axis h)
def surface (n : ℕ) : Measure (Fin n → ℂ) := ∑ h : Fin n,face h

instance : IsFiniteMeasure circle := by unfold circle;infer_instance
instance : IsFiniteMeasure disk := ⟨by simp [disk]⟩
instance {n : ℕ} (h i : Fin n) : IsFiniteMeasure (axis h i) := by unfold axis;split <;> infer_instance
instance {n : ℕ} (h : Fin n) : IsFiniteMeasure (face h) := by unfold face;infer_instance

def monomial {n : ℕ} (j : Fin n → ℕ) (z : Fin n → ℂ) : ℂ := ∏ i,z i ^ j i

private theorem arc_moment (j : ℕ) : (∫ z,‖z‖^(2*j) ∂circle)=2*Real.pi := by
  have c : Continuous (fun t : ℝ=>Complex.exp ((t:ℂ)*I)) := by fun_prop
  rw [circle,integral_map c.aemeasurable (by fun_prop : Continuous (fun z : ℂ=>‖z‖^(2*j))).aestronglyMeasurable]
  simp [Complex.norm_exp_ofReal_mul_I,Measure.real,Real.volume_Ioc,Real.pi_pos.le]

private theorem axis_moment {n : ℕ} (h i : Fin n) (j : ℕ) :
    (∫ z,‖z‖^(2*j) ∂axis h i) = if i=h then 2*Real.pi else Real.pi/((j:ℝ)+1) := by
  by_cases eq : i=h
  · simp [axis,eq,arc_moment]
  · simp [axis,eq,disk,BidiscMoments.disc_moment]

theorem face_squared {n : ℕ} (h : Fin n) (j : Fin n → ℕ) :
    (∫ z,‖monomial j z‖^2 ∂face h) =
      2*Real.pi^n*((j h:ℝ)+1)/(∏ i,((j i:ℝ)+1)) := by
  have v (z : Fin n → ℂ) : ‖monomial j z‖^2=∏ i, ‖z i‖^(2*j i) := by
    simp [monomial,norm_prod,norm_pow,←Finset.prod_pow,←pow_mul,Nat.mul_comm]
  simp_rw [v]
  rw [face,integral_fintype_prod_eq_prod (fun i z=>‖z‖^(2*j i))]
  simp_rw [axis_moment]
  have factor (i : Fin n) : (if i=h then 2*Real.pi else Real.pi/((j i:ℝ)+1)) =
      (Real.pi/((j i:ℝ)+1))*(if i=h then 2*((j h:ℝ)+1) else 1) := by
    by_cases eq : i=h
    · subst i;simp;field_simp
    · simp [eq]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib]
  simp [Finset.prod_const]
  <;> ring



private theorem axis_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} (h i : Fin n) {f : ℂ → F} (c : Continuous f) : Integrable f (axis h i) := by
  by_cases e : i=h
  · rw [axis,if_pos e,circle]
    have chart : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*I)) := by fun_prop
    apply (integrable_map_measure c.aestronglyMeasurable chart.aemeasurable).2
    exact ((c.comp chart).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · rw [axis,if_neg e,disk]
    exact (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem squared_norm {n : ℕ} (j : Fin n → ℕ) :
    (∫ z, ‖monomial j z‖^2 ∂surface n) =
      2*Real.pi^n*(∑ i,((j i:ℝ)+1))/(∏ i,((j i:ℝ)+1)) := by
  have integrable (h : Fin n) : Integrable (fun z=>‖monomial j z‖^2) (face h) := by
    have v (z : Fin n → ℂ) : ‖monomial j z‖^2=∏ i, ‖z i‖^(2*j i) := by
      simp [monomial,norm_prod,norm_pow,←Finset.prod_pow,←pow_mul,Nat.mul_comm]
    simp_rw [v]
    exact Integrable.fintype_prod_dep (μ:=axis h) (f:=fun i (z:ℂ)=>‖z‖^(2*j i)) (fun i=>axis_integrable h i (by fun_prop))
  rw [surface,integral_finsetSum_measure (fun i _=>integrable i)]
  simp_rw [face_squared]
  rw [← Finset.sum_div,← Finset.mul_sum]

private theorem axis_off {n : ℕ} (h i : Fin n) {j k : ℕ} (apart : j≠k) :
    (∫ z, BidiscOrthogonality.mixed j k z ∂axis h i)=0 := by
  by_cases e : i=h
  · rw [axis,if_pos e,circle]
    have chart : Continuous (fun t : ℝ=>Complex.exp ((t:ℂ)*I)) := by fun_prop
    have c : Continuous (BidiscOrthogonality.mixed j k) := by unfold BidiscOrthogonality.mixed;fun_prop
    rw [integral_map chart.aemeasurable c.aestronglyMeasurable]
    exact BidiscOrthogonality.arc_zero apart
  · simpa [axis,e,disk] using BidiscOrthogonality.disc_zero apart

theorem orthogonal {n : ℕ} {j k : Fin n → ℕ} (apart : j≠k) :
    (∫ z, monomial j z * conj (monomial k z) ∂surface n) = 0 := by
  classical
  obtain ⟨a,ne⟩ : ∃ a, j a≠k a := by by_contra! all;exact apart (funext all)
  have v (z : Fin n → ℂ) : monomial j z*conj (monomial k z)=
      ∏ i,BidiscOrthogonality.mixed (j i) (k i) (z i) := by
    simp [monomial,BidiscOrthogonality.mixed,map_prod,Finset.prod_mul_distrib]
  simp_rw [v]
  have integ (h : Fin n) : Integrable (fun z : Fin n → ℂ=>∏ i,BidiscOrthogonality.mixed (j i) (k i) (z i)) (face h) := by
    exact Integrable.fintype_prod_dep (μ:=axis h) (f:=fun i=>BidiscOrthogonality.mixed (j i) (k i)) (fun i=>axis_integrable h i (by unfold BidiscOrthogonality.mixed;fun_prop))
  rw [surface,integral_finsetSum_measure (fun i _=>integ i)]
  apply Finset.sum_eq_zero
  intro h _
  rw [face,integral_fintype_prod_eq_prod (fun i z=>BidiscOrthogonality.mixed (j i) (k i) z)]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (axis_off h a ne)

end PolydiscMoments
