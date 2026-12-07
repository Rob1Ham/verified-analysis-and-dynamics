import CircleHalfspace
import Mathlib.MeasureTheory.Group.Prod
noncomputable section
open Set MeasureTheory Filter Complex
open scoped ENNReal Topology
namespace PolydiscAngular
open CauchyLp PositiveBidisc
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

abbrev AngularTorus (d : Type*) := d → Angle
def angularHaar (d : Type*) [Fintype d] : Measure (AngularTorus d) := Measure.pi (fun _ => circleHaar)
instance {d : Type*} [Fintype d] : IsProbabilityMeasure (angularHaar d) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
instance {d : Type*} [Fintype d] : (angularHaar d).IsAddRightInvariant := inferInstanceAs (Measure.pi _).IsAddRightInvariant

def monomial {d : Type*} [Fintype d] (j : d → ℤ) : C(AngularTorus d,ℂ) :=
  ⟨fun x => ∏ i, fourier (j i) (x i),continuous_finsetProd _ (fun i _ => (fourier (j i)).continuous.comp (continuous_apply i))⟩

def polynomial {d ι : Type*} [Fintype d] (s : Finset ι) (j : ι → d → ℤ) (a : ι → ℂ) :
    C(AngularTorus d,ℂ) := ∑ i∈s, a i • monomial (j i)

def direction {d : Type*} (v : d → ℤ) (u : Angle) : AngularTorus d := fun i => v i • u

def index {d : Type*} [Fintype d] (b : ℤ) (v j : d → ℤ) := b + ∑ i, j i * v i

private theorem prod_character {d : Type*} (s : Finset d) (j : d → ℤ) (u : Angle) :
    (∏ i∈s, fourier (j i) u) = fourier (∑ i∈s, j i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,fourier_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_add]

theorem translated_mode {d : Type*} [Fintype d] (b : ℤ) (v j : d → ℤ) (x : AngularTorus d) (u : Angle) :
    fourier b u * monomial j (x+direction v u) = monomial j x * fourier (index b v j) u := by
  have each (i : d) :
      fourier (j i) ((x+direction v u) i) = fourier (j i) (x i)*fourier (j i*v i) u := by
    change ((AddCircle.toCircle (j i • (x i+v i • u))) : ℂ) = _
    simp only [zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,smul_smul,fourier_apply]
  simp only [monomial,ContinuousMap.coe_mk,each,Finset.prod_mul_distrib,prod_character,index,fourier_add]
  ring

private theorem slice_identity {d ι : Type*} [Fintype d] (s : Finset ι) (j : ι→d→ℤ) (a : ι→ℂ)
    (b : ℤ) (v : d→ℤ) (x : AngularTorus d) (u : Angle) :
    circlePoly s (fun i => index b v (j i)) (fun i => a i*monomial (j i) x) u =
      fourier b u * polynomial s j a (x+direction v u) := by
  simp only [circlePoly,polynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq := translated_mode b v (j i) x u
  linear_combination -(a i)*eq

private theorem orbit_power {d : Type*} [Fintype d] (v : d → ℤ) {p : ℝ} (hp : 1<p)
    (f : C(AngularTorus d,ℂ)) :
    (∫ x, (∫ u, ‖f (x+direction v u)‖^p ∂circleHaar) ∂angularHaar d)
      = ∫ x, ‖f x‖^p ∂angularHaar d := by
  let H (x : AngularTorus d) (u : Angle) := ‖f (x+direction v u)‖^p
  have dc : Continuous (direction v) := continuous_pi (fun i => continuous_zsmul (v i))
  have hc : Continuous (Function.uncurry H) :=
    (f.continuous.comp (continuous_fst.add (dc.comp continuous_snd))).norm.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le)
  have hi := hc.integrable_of_hasCompactSupport (μ:=(angularHaar d).prod circleHaar) (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap (f:=H) hi]
  have fixed (u:Angle) : (∫ x, H x u ∂angularHaar d) = ∫ x, ‖f x‖^p ∂angularHaar d :=
    integral_add_right_eq_self (fun x => ‖f x‖^p) (direction v u)
  simp only [fixed,integral_const,probReal_univ,one_smul]

/-- An arbitrary integer affine half-space projects a finite torus polynomial with
an Lᵖ bound independent of its direction, offset, and support. Boundary modes are retained. -/
theorem halfspace_power {d ι : Type*} [Fintype d] {p : ℝ} (hp : 1<p)
    (s : Finset ι) (j : ι → d → ℤ) (a : ι → ℂ) (b : ℤ) (v : d → ℤ) :
    (∫ x, ‖polynomial s j (fun i => if 0 ≤ index b v (j i) then a i else 0) x‖^p ∂angularHaar d)
       ≤ (32*exponentLoss p)^p * ∫ x, ‖polynomial s j a x‖^p ∂angularHaar d := by
  let f := polynomial s j a
  let g := polynomial s j (fun i => if 0 ≤ index b v (j i) then a i else 0)
  let C := (32*exponentLoss p)^p
  let V (F : C(AngularTorus d,ℂ)) (x : AngularTorus d) (u : Angle) := ‖F (x+direction v u)‖^p
  have slice (x : AngularTorus d) : (∫ u, V g x u ∂circleHaar) ≤ C * ∫ u, V f x u ∂circleHaar := by
    have h := half_circle_power hp s (fun i => index b v (j i)) (fun i => a i*monomial (j i) x)
    have select (i : ι) : (if 0 ≤ index b v (j i) then a i*monomial (j i) x else 0) =
      (if 0 ≤ index b v (j i) then a i else 0)*monomial (j i) x := by split_ifs <;> simp
    simp only [select,slice_identity,norm_mul,show ∀ u : Angle, ‖fourier b u‖=1 from fun _ => Circle.norm_coe _,one_mul] at h
    exact h
  have vi (F : C(AngularTorus d,ℂ)) : Integrable (fun x => ∫ u, V F x u ∂circleHaar) (angularHaar d) := by
    have dc : Continuous (direction v) := continuous_pi (fun i => continuous_zsmul (v i))
    have hc : Continuous (Function.uncurry (V F)) :=
      (F.continuous.comp (continuous_fst.add (dc.comp continuous_snd))).norm.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le)
    exact (hc.integrable_of_hasCompactSupport (μ:=(angularHaar d).prod circleHaar)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  have full := integral_mono (vi g) ((vi f).const_mul C) slice
  change (∫ x, (∫ u, ‖g (x+direction v u)‖^p ∂circleHaar) ∂angularHaar d) ≤
    ∫ x, C*(∫ u, ‖f (x+direction v u)‖^p ∂circleHaar) ∂angularHaar d at full
  rwa [integral_const_mul,orbit_power _ hp g,orbit_power _ hp f] at full

/-- Lᵖ normalization for the same genuine Haar measure as in the directional estimate. -/
def torusClass {d : Type*} [Fintype d] (P : ℝ≥0∞) [Fact (1≤P)] :
    C(AngularTorus d,ℂ) →L[ℂ] Lp ℂ P (angularHaar d) := ContinuousMap.toLp P _ ℂ

theorem torusClass_norm {d : Type*} [Fintype d] {p : ℝ} (hp : 1<p)
    [Fact (1≤ENNReal.ofReal p)] (f : C(AngularTorus d,ℂ)) :
    ‖torusClass (ENNReal.ofReal p) f‖ = (∫ x, ‖f x‖^p ∂angularHaar d)^p⁻¹ := by
  have pos := zero_lt_one.trans hp
  rw [Lp.norm_def]
  have h : (torusClass (ENNReal.ofReal p) f : AngularTorus d → ℂ) =ᵐ[angularHaar d] f :=
    ContinuousMap.coeFn_toLp (p:=ENNReal.ofReal p) (𝕜:=ℂ) (angularHaar d) f
  rw [eLpNorm_congr_ae h,MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr pos) ENNReal.ofReal_ne_top
    (f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _

theorem halfspace_norm {d ι : Type*} [Fintype d] {p : ℝ} (hp : 1<p)
    [Fact (1≤ENNReal.ofReal p)] (s : Finset ι) (j : ι → d → ℤ) (a : ι → ℂ) (b : ℤ) (v : d → ℤ) :
    ‖torusClass (ENNReal.ofReal p) (polynomial s j (fun i => if 0 ≤ index b v (j i) then a i else 0))‖
      ≤ (32*exponentLoss p)*‖torusClass (ENNReal.ofReal p) (polynomial s j a)‖ := by
  rw [torusClass_norm hp,torusClass_norm hp]
  have hn (f : C(AngularTorus d,ℂ)) : 0≤∫ x, ‖f x‖^p ∂angularHaar d :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have cp : 0≤32*exponentLoss p := mul_nonneg (by norm_num) (loss_pos hp).le
  have pos := zero_lt_one.trans hp
  have h := Real.rpow_le_rpow (hn _) (halfspace_power hp s j a b v) (inv_pos.mpr pos).le
  rwa [Real.mul_rpow (Real.rpow_nonneg cp _) (hn _),←Real.rpow_mul cp,mul_inv_cancel₀ pos.ne',Real.rpow_one] at h
end PolydiscAngular
