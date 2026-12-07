/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SignedContraction
noncomputable section
open Set Metric Filter MeasureTheory Real CapCoordinates SphericalHarmonics
open scoped Topology NNReal
namespace SphereExtension
abbrev Surface (m:ℕ) := SpherePoisson.S (m+1)
abbrev SpaceC (m:ℕ) := C(Surface m,ℝ)
abbrev SpaceL1 (m:ℕ) := Lp ℝ 1 (SpherePoisson.μ (m+1))
abbrev Data (m:ℕ) := Σ ι:Type, FiniteHeatData m ι

def inclusion (m:ℕ) : SpaceC m →L[ℝ] SpaceL1 m := ContinuousMap.toLp 1 (SpherePoisson.μ (m+1)) ℝ

def observedC {m:ℕ} (t:ℝ≥0) (A:Data m) : SpaceC m :=
  (⟨_,A.2.continuous_temperature⟩ : C(ℝ × Surface m,ℝ)).curry (t:ℝ)

def observedL1 {m:ℕ} (t:ℝ≥0) (A:Data m) : SpaceL1 m := inclusion m (observedC t A)

@[simp] theorem observedC_apply {m:ℕ} (t:ℝ≥0) (A:Data m) (x:Surface m) : observedC t A x=A.2.temperature (t:ℝ) x := rfl

theorem continuous_orbitC {m:ℕ} (A:Data m) : Continuous (fun t => observedC t A) :=
  ((⟨_,A.2.continuous_temperature⟩ : C(ℝ × Surface m,ℝ)).curry.continuous).comp NNReal.continuous_coe

theorem dense_orbitC {m:ℕ} (hm:1≤m) : DenseRange (observedC (m:=m) 0) := by
  apply (SpherePolynomial.dense_continuous_span hm).mono
  rintro f ⟨ι,A,eq⟩
  exact ⟨⟨ι,A⟩,ContinuousMap.ext eq⟩

theorem dense_orbitL1 {m:ℕ} (hm:1≤m) : DenseRange (observedL1 (m:=m) 0) := by
  apply (SpherePolynomial.dense_surface_L1_span hm).mono
  rintro _ ⟨f,⟨ι,A,eq⟩,rfl⟩
  refine ⟨⟨ι,A⟩,congrArg (inclusion m) (ContinuousMap.ext eq)⟩

theorem observedC_contract {m:ℕ} (t:ℝ≥0) (A B:Data m) :
    dist (observedC t A) (observedC t B)≤dist (observedC 0 A) (observedC 0 B) := by
  simp only [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have init (y:Surface m) : |A.2.temperature 0 y-B.2.temperature 0 y|≤‖observedC 0 A-observedC 0 B‖ := by
    simpa only [ContinuousMap.sub_apply,observedC_apply,NNReal.coe_zero,Real.norm_eq_abs] using
      (observedC 0 A-observedC 0 B).norm_coe_le_norm y
  exact A.2.uniform_contraction B.2 _ init t.property x

theorem inclusion_ae {m:ℕ} (f:SpaceC m) : (fun x => inclusion m f x)=ᵐ[SpherePoisson.μ (m+1)] f :=
  ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℝ) (SpherePoisson.μ (m+1)) f

theorem inclusion_distance {m:ℕ} (f g:SpaceC m) : dist (inclusion m f) (inclusion m g)=
    ∫x:Surface m,|f x-g x| ∂SpherePoisson.μ (m+1) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [inclusion_ae f,inclusion_ae g] with x a b
  simp [a,b,Real.dist_eq]

theorem observedL1_contract {m:ℕ} (hm:1≤m) (t:ℝ≥0) (A B:Data m) :
    dist (observedL1 t A) (observedL1 t B)≤dist (observedL1 0 A) (observedL1 0 B) := by
  simp only [observedL1,inclusion_distance,observedC_apply,NNReal.coe_zero]
  exact A.2.signed_L1_distance hm B.2 t.property

def addData {m:ℕ} (A B:Data m) : Data m := ⟨_,A.2.difference ((FiniteHeatData.constant m 0).difference B.2)⟩

def scaleData {m:ℕ} (c:ℝ) (A:Data m) : Data m := ⟨A.1,{
  terms:=A.2.terms, degree:=A.2.degree, mode:=fun i z => c*A.2.mode i z,
  harmonic:=fun i hi => (A.2.harmonic i hi).const_smul (c:=c),
  homogeneous:=fun i hi r z hr => by rw [A.2.homogeneous i hi r z hr];ring }⟩

def rebaseData {m:ℕ} (s:ℝ≥0) (A:Data m) : Data m := ⟨_,A.2.advance (s:ℝ)⟩

theorem observedC_add {m:ℕ} (t:ℝ≥0) (A B:Data m) : observedC t (addData A B)=observedC t A+observedC t B := by
  ext x;simp [addData,FiniteHeatData.temperature_difference]

theorem observedC_scale {m:ℕ} (t:ℝ≥0) (c:ℝ) (A:Data m) : observedC t (scaleData c A)=c • observedC t A := by
  ext x
  simp only [ContinuousMap.smul_apply,smul_eq_mul,observedC_apply,scaleData,FiniteHeatData.temperature,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _;ring

theorem observedC_rebase {m:ℕ} (t s:ℝ≥0) (A:Data m) : observedC t (rebaseData s A)=observedC (s+t) A := by
  ext x;exact A.2.temperature_semigroup _ _ _
end SphereExtension
