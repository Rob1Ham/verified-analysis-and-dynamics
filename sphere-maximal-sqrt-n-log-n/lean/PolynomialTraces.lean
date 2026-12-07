/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import HarmonicPolynomials
import HeatComparison
noncomputable section
open Set MvPolynomial CapCoordinates
open SphericalHarmonics
namespace SpherePolynomial

def coordinate {n:ℕ} (i:Fin n) : C(SpherePoisson.S n,ℝ) :=
  ⟨fun x => (x:E n) i, (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp continuous_subtype_val⟩

def restriction (n:ℕ) : P n →ₐ[ℝ] C(SpherePoisson.S n,ℝ) := MvPolynomial.aeval coordinate

theorem restriction_apply {n:ℕ} (p:P n) (x:SpherePoisson.S n) : restriction n p x=value p x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restriction,value]
  | add p q hp hq => simp [value,map_add,ContinuousMap.add_apply,hp,hq]
  | mul_X p i hp => simp [value,restriction,ContinuousMap.mul_apply,coordinate] at hp ⊢;rw [hp];rfl

def generators (n:ℕ) : Set C(SpherePoisson.S n,ℝ) := {f | ∃ (k:ℕ) (p:P n),p.IsHomogeneous k ∧ lap p=0 ∧ restriction n p=f}

def harmonicSpan (n:ℕ) := Submodule.span ℝ (generators n)

theorem single_mem {n k:ℕ} {p:P n} (hom:p.IsHomogeneous k) (harm:lap p=0) : restriction n p∈harmonicSpan n :=
  Submodule.subset_span ⟨k,p,hom,harm,rfl⟩

/-- Coordinate polynomial restrictions separate points of the actual sphere. -/
theorem coordinates_separate (n:ℕ) : (restriction n).range.SeparatesPoints := by
  intro x y ne
  have diff : ∃ i:Fin n,(x:E n) i≠(y:E n) i := by
    by_contra! h
    exact ne (Subtype.ext (PiLp.ext h))
  obtain ⟨i,neq⟩ := diff
  refine ⟨_,⟨restriction n (X i),⟨X i,rfl⟩,rfl⟩,?_⟩
  simpa [restriction_apply,value] using neq

/-- Uniform approximation by ambient polynomial restrictions. -/
theorem polynomial_approximation {n:ℕ} (f:C(SpherePoisson.S n,ℝ)) {ε:ℝ} (ep:0<ε) :
    ∃ p:P n, ‖restriction n p-f‖<ε := by
  obtain ⟨g,near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (restriction n).range (coordinates_separate n) f ε ep
  obtain ⟨p,hp⟩ := g.property
  exact ⟨p,hp ▸ near⟩

def admitsExpansion {m:ℕ} (f:C(SpherePoisson.S (m+1),ℝ)) : Prop :=
  ∃ (ι:Type) (A:FiniteHeatData m ι), ∀ x:SpherePoisson.S (m+1), A.temperature 0 x=f x

/-- Every finite real linear combination of the polynomial generators is
represented by the same actual finite heat data used for comparison. -/
theorem span_expansion {m:ℕ} {f:C(SpherePoisson.S (m+1),ℝ)} (mem:f∈harmonicSpan (m+1)) : admitsExpansion f := by
  induction mem using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,p,hom,harm,rfl⟩ := hf
    let A : FiniteHeatData m Unit := {
      terms:={ () }, degree:=fun _ => k, mode:=fun _ => value p,
      harmonic:=fun _ _ => (harmonic_value p harm).mono (subset_univ _),
      homogeneous:=fun _ _ r z _ => homogeneous_value hom r z }
    exact ⟨Unit,A,fun x => by simp [A,FiniteHeatData.temperature_zero,restriction_apply]⟩
  | zero => exact ⟨Unit,FiniteHeatData.constant m 0,fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨ι,A,a⟩ := hf
    obtain ⟨κ,B,b⟩ := hg
    let Z := FiniteHeatData.constant m 0
    exact ⟨_,A.difference (Z.difference B),fun x => by simp [Z,FiniteHeatData.temperature_difference,a,b]⟩
  | smul r f _ hf =>
    obtain ⟨ι,A,a⟩ := hf
    let B : FiniteHeatData m ι := {
      terms:=A.terms, degree:=A.degree, mode:=fun i z => r*A.mode i z,
      harmonic:=fun i hi => (A.harmonic i hi).const_smul (c:=r),
      homogeneous:=fun i hi t z ht => by rw [A.homogeneous i hi t z ht];ring }
    refine ⟨ι,B,fun x => ?_⟩
    rw [FiniteHeatData.temperature_zero,ContinuousMap.smul_apply,smul_eq_mul,←a x,FiniteHeatData.temperature_zero,Finset.mul_sum]
end SpherePolynomial
