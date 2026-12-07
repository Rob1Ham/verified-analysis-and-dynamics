/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import AngularHeat
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Set Metric Filter MeasureTheory InnerProductSpace Real
open scoped Topology Laplacian
open CapCoordinates
namespace SphericalHarmonics

private theorem second_nonneg_at_min {f:ℝ → ℝ} {x:ℝ} (min:IsLocalMin f x) (c:ContinuousAt f x) :
    0≤deriv (deriv f) x := by
  by_contra! neg
  have max := isLocalMax_of_deriv_deriv_neg neg min.deriv_eq_zero c
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [min,max] with y low high using le_antisymm high low
  have z := eq.deriv.deriv_eq
  simp at z
  linarith

/-- Parabolic comparison with zero on the actual compact sphere. A
negative space-time minimum of the strictly tilted solution would give
opposite signs for the angular trace and for the derivative from the left. -/
theorem spherical_heat_nonnegative {m:ℕ} (v:ℝ → E (m+1) → ℝ) (T:ℝ) (Tp:0≤T)
    (joint:Continuous (fun p:ℝ × SpherePoisson.S (m+1) => v p.1 p.2))
    (initial:∀ x:SpherePoisson.S (m+1),0≤v 0 x)
    (heat:∀ t∈Icc 0 T, ∀ x:SpherePoisson.S (m+1), HasDerivAt (fun u => v u x)
      (∑ j:Fin m, deriv (deriv (fun u => v t (SphereDimension.circle (x:E (m+1)) (radialFrame x j.succ) u))) 0) t) :
    ∀ x:SpherePoisson.S (m+1), 0≤v T x := by
  intro x
  by_contra! bad
  let ε := -v T x/(2*(T+1))
  have ep : 0<ε := div_pos (neg_pos.mpr bad) (by linarith)
  let w (p:ℝ × SpherePoisson.S (m+1)) := v p.1 p.2+ε*p.1
  have wc : Continuous w := joint.add (continuous_const.mul continuous_fst)
  let K := Icc (0:ℝ) T ×ˢ (univ:Set (SpherePoisson.S (m+1)))
  have memK : (T,x)∈K := ⟨⟨Tp,le_rfl⟩,mem_univ _⟩
  obtain ⟨⟨t,z⟩,tz,attain⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn ⟨(T,x),memK⟩ wc.continuousOn
  have minAt : w (t,z)≤w (T,x) := attain memK
  have eqε : ε*(2*(T+1))= -v T x := by dsimp [ε];field_simp
  have finalNeg : w (T,x)<0 := by change v T x+ε*T<0; nlinarith [mul_nonneg ep.le Tp]
  have valNeg := minAt.trans_lt finalNeg
  have tpos : 0<t := by
    apply lt_of_le_of_ne tz.1.1
    rintro rfl
    exact (not_lt_of_ge (initial z)) (by simpa [w] using valNeg)
  have timeMin : IsMinOn (fun s:ℝ => v s z+ε*s) (Icc 0 T) t := by
    intro s hs
    exact attain (show (s,z)∈K from ⟨hs,mem_univ _⟩)
  have trace : 0≤∑ j:Fin m,deriv (deriv (fun u => v t (SphereDimension.circle (z:E (m+1)) (radialFrame z j.succ) u))) 0 := by
    apply Finset.sum_nonneg
    intro j _
    let p : ℝ → SpherePoisson.S (m+1) := fun u => ⟨SphereDimension.circle (z:E (m+1)) (radialFrame z j.succ) u,
      mem_sphere_zero_iff_norm.mpr (radialFrame_circle z j u)⟩
    have p0 : p 0=z := Subtype.ext (by simp [p,SphereDimension.circle])
    have pc : Continuous p := continuous_induced_rng.mpr (show Continuous
      (fun u:ℝ => cos u • (z:E (m+1)) + sin u • (radialFrame z j.succ)) by fun_prop)
    have mc : IsLocalMin (fun u:ℝ => v t (p u)) 0 := by
      apply Eventually.of_forall
      intro u
      change v t (p 0)≤v t (p u)
      rw [p0]
      have hz := attain (show (t,p u)∈K from ⟨tz.1,mem_univ _⟩)
      change v t z+ε*t≤v t (p u)+ε*t at hz
      linarith
    exact second_nonneg_at_min mc (joint.comp (continuous_const.prodMk pc)).continuousAt
  let L := ∑ j:Fin m,deriv (deriv (fun u => v t (SphereDimension.circle (z:E (m+1)) (radialFrame z j.succ) u))) 0
  have dt : HasDerivAt (fun s:ℝ => v s z+ε*s) (L+ε) t := by
    simpa only [L,Pi.add_def,id_eq,mul_one] using (heat t tz.1 z).add ((hasDerivAt_id t).const_mul ε)
  have back : (0:ℝ)-t ∈ posTangentConeAt (Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset (convex_Icc _ _ |>.segment_subset tz.1 ⟨le_rfl,Tp⟩)
  have slope := timeMin.isLocalMinOn.hasFDerivWithinAt_nonneg dt.hasFDerivAt.hasFDerivWithinAt back
  change 0≤((0:ℝ)-t) • (L+ε) at slope
  have plus : 0<L+ε := add_pos_of_nonneg_of_pos trace ep
  exact (not_le_of_gt (mul_pos tpos plus)) (by simpa using slope)

/-- A finite representation of real boundary data by homogeneous harmonics.
Different representations, including repeated degrees, are permitted. -/
structure FiniteHeatData (m:ℕ) (ι:Type*) where
  terms : Finset ι
  degree : ι → ℕ
  mode : ι → E (m+1) → ℝ
  harmonic : ∀ i∈terms, HarmonicOnNhd (mode i) (ball 0 1)
  homogeneous : ∀ i∈terms, ∀ (r:ℝ) (z:E (m+1)), 0≤r → mode i (r • z)=r^(degree i)*mode i z

namespace FiniteHeatData
variable {m:ℕ} {ι κ:Type*}

def temperature (A:FiniteHeatData m ι) (t:ℝ) (z:E (m+1)) : ℝ :=
  ∑ i∈A.terms, exp (-((A.degree i:ℝ)*(A.degree i+(m+1)-2))*t)*A.mode i z

theorem temperature_zero (A:FiniteHeatData m ι) (z:E (m+1)) : A.temperature 0 z=∑ i∈A.terms,A.mode i z := by
  simp [temperature]

theorem continuous_temperature (A:FiniteHeatData m ι) :
    Continuous (fun p:ℝ × SpherePoisson.S (m+1) => A.temperature p.1 p.2) := by
  unfold temperature
  apply continuous_finsetSum
  intro i hi
  have cont : Continuous (A.mode i) := continuousOn_univ.mp
    (harmonic_from_ball (A.degree i) (A.harmonic i hi) (A.homogeneous i hi)).continuousOn
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    (cont.comp (continuous_subtype_val.comp continuous_snd))

/-- The finite classical heat solution preserves nonnegativity of its full
boundary datum. Individual modes may change sign. -/
theorem nonnegative (A:FiniteHeatData m ι) (initial:∀ x:SpherePoisson.S (m+1),0≤A.temperature 0 x)
    {t:ℝ} (tp:0≤t) (x:SpherePoisson.S (m+1)) : 0≤A.temperature t x := by
  apply spherical_heat_nonnegative A.temperature t tp A.continuous_temperature initial _ x
  intro u _ z
  exact (finite_heat_equation A.terms A.degree A.mode A.harmonic A.homogeneous z).2 u

/-- The difference is formed by adjoining the two finite families of modes. -/
def difference (A:FiniteHeatData m ι) (B:FiniteHeatData m κ) : FiniteHeatData m (ι ⊕ κ) where
  terms := A.terms.disjSum B.terms
  degree := Sum.elim A.degree B.degree
  mode := Sum.elim A.mode (fun i z => -B.mode i z)
  harmonic := by
    rintro (i|j) h
    · exact A.harmonic i (Finset.inl_mem_disjSum.mp h)
    · exact (B.harmonic j (Finset.inr_mem_disjSum.mp h)).neg
  homogeneous := by
    rintro (i|j) h r z hr
    · exact A.homogeneous i (Finset.inl_mem_disjSum.mp h) r z hr
    · simp only [Sum.elim_inr,B.homogeneous j (Finset.inr_mem_disjSum.mp h) r z hr,mul_neg]

theorem temperature_difference (A:FiniteHeatData m ι) (B:FiniteHeatData m κ) (t:ℝ) (z:E (m+1)) :
    (A.difference B).temperature t z=A.temperature t z-B.temperature t z := by
  simp [temperature,difference,Finset.sum_disjSum,sub_eq_add_neg]

/-- Order comparison permits completely different representations at time zero. -/
theorem comparison (A:FiniteHeatData m ι) (B:FiniteHeatData m κ)
    (ordered:∀ x:SpherePoisson.S (m+1), A.temperature 0 x≤B.temperature 0 x)
    {t:ℝ} (tp:0≤t) (x:SpherePoisson.S (m+1)) : A.temperature t x≤B.temperature t x := by
  have init (y:SpherePoisson.S (m+1)) : 0≤(B.difference A).temperature 0 y := by
    rw [temperature_difference]; exact sub_nonneg.mpr (ordered y)
  have res := (B.difference A).nonnegative init tp x
  rw [temperature_difference] at res
  exact sub_nonneg.mp res

def constant (m:ℕ) (c:ℝ) : FiniteHeatData m Unit where
  terms := {()}
  degree := fun _ => 0
  mode := fun _ _ => c
  harmonic := fun _ _ => harmonicOnNhd_const c
  homogeneous := by simp

@[simp] theorem temperature_constant (c t:ℝ) (z:E (m+1)) : (constant m c).temperature t z=c := by
  simp [temperature,constant]

/-- Uniform contraction on the actual boundary traces, stated pointwise for
any common bound C on the initial difference. -/
theorem uniform_contraction (A:FiniteHeatData m ι) (B:FiniteHeatData m κ) (C:ℝ)
    (bound:∀ x:SpherePoisson.S (m+1), |A.temperature 0 x-B.temperature 0 x|≤C)
    {t:ℝ} (tp:0≤t) (x:SpherePoisson.S (m+1)) : |A.temperature t x-B.temperature t x|≤C := by
  have upper (y:SpherePoisson.S (m+1)) : (A.difference B).temperature 0 y≤(constant m C).temperature 0 y := by
    rw [temperature_difference,temperature_constant]; exact (abs_le.mp (bound y)).2
  have lower (y:SpherePoisson.S (m+1)) : (constant m (-C)).temperature 0 y≤(A.difference B).temperature 0 y := by
    rw [temperature_difference,temperature_constant]; exact (abs_le.mp (bound y)).1
  have high := comparison _ _ upper tp x
  have low := comparison _ _ lower tp x
  simp only [temperature_difference,temperature_constant] at low high
  exact abs_le.mpr ⟨low,high⟩

/-- Two finite representations of the same sphere function determine the
same temperature at all nonnegative times. -/
theorem trace_independent (A:FiniteHeatData m ι) (B:FiniteHeatData m κ)
    (same:∀ x:SpherePoisson.S (m+1), A.temperature 0 x=B.temperature 0 x)
    {t:ℝ} (tp:0≤t) (x:SpherePoisson.S (m+1)) : A.temperature t x=B.temperature t x :=
  (comparison A B (fun y => (same y).le) tp x).antisymm (comparison B A (fun y => (same y).ge) tp x)

/-- Representation of the time-s datum in the same finite harmonic family. -/
def advance (A:FiniteHeatData m ι) (s:ℝ) : FiniteHeatData m ι where
  terms := A.terms
  degree := A.degree
  mode := fun i z => exp (-((A.degree i:ℝ)*(A.degree i+(m+1)-2))*s)*A.mode i z
  harmonic := fun i hi => (A.harmonic i hi).const_smul (c:=exp (-((A.degree i:ℝ)*(A.degree i+(m+1)-2))*s))
  homogeneous := by
    intro i hi r z hr
    rw [A.homogeneous i hi r z hr]
    ring

/-- The positive, uniformly contractive finite evolution satisfies the time
composition law, pointwise on the same sphere. -/
theorem temperature_semigroup (A:FiniteHeatData m ι) (s t:ℝ) (z:E (m+1)) :
    (A.advance s).temperature t z=A.temperature (s+t) z := by
  unfold temperature advance
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [←mul_assoc,←Real.exp_add]
  ring_nf
end FiniteHeatData
end SphericalHarmonics
