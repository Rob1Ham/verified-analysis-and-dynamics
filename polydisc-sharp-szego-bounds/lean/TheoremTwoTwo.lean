import ProjectionExtensionN
import HigherInclusion
noncomputable section
open Set MeasureTheory Filter Function Topology
open scoped ENNReal
namespace PolydiscSurface
open PolydiscMoments PolydiscKernel HardyDensity
variable (d:ℕ)(p:ℝ)(hp:1<p)[Fact (1≤ENNReal.ofReal p)]

theorem agrees_on_intersection (x:SpaceN (d+1) (ENNReal.ofReal p))(y:L2 (d+1))
    (xy:(x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)] y):
    (surfaceSzego d p hp x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)] (SzegoSection.hardy _).starProjection y := by
  let n:=d+1
  obtain ⟨g,gp,g2⟩:=common_exponent_approximation ENNReal.ofReal_ne_top x y xy
  let z:=fun i=>projectedCoefficient n (g i)
  let w:=fun i=>surfaceSzego d p hp (mixedPolyMap (ENNReal.ofReal p) (g i))
  have eq(i:ℕ):(w i:(Fin n→ℂ)→ℂ)=ᵐ[surface n] z i:=by
    unfold w;rw [szego_on_polynomials];exact (coeff_mem hp (g i)).coeFn_toLp
  have wp:Tendsto w atTop (𝓝 (surfaceSzego d p hp x)):=((surfaceSzego d p hp).continuous.tendsto x).comp gp
  have z2:Tendsto z atTop (𝓝 ((SzegoSection.hardy n).starProjection y)):=((SzegoSection.hardy n).starProjection.continuous.tendsto y).comp g2
  exact tendstoInMeasure_ae_unique (TendstoInMeasure.congr_left eq (tendstoInMeasure_of_tendsto_Lp wp)) (tendstoInMeasure_of_tendsto_Lp z2)

theorem szego_idempotent (x:SpaceN (d+1) (ENNReal.ofReal p)):
    surfaceSzego d p hp (surfaceSzego d p hp x)=surfaceSzego d p hp x := by
  let n:=d+1
  let T:=surfaceSzego d p hp
  have con:Continuous T:=T.continuous
  refine (mixed_lp_dense (n:=n) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).induction_on x (isClosed_eq (con.comp con) con) ?_
  intro f
  let w:=onCoefficient d p hp f
  let z:=projectedCoefficient n f
  have eq:(w:(Fin n→ℂ)→ℂ)=ᵐ[surface n] z:=(coeff_mem hp f).coeFn_toLp
  have a:=agrees_on_intersection d p hp w z eq
  have fix:(SzegoSection.hardy n).starProjection z=z:=Submodule.starProjection_eq_self_iff.mpr ((SzegoSection.hardy n).orthogonalProjectionOnto (mixedPolyMap 2 f)).property
  rw [fix] at a
  change surfaceSzego d p hp (surfaceSzego d p hp (mixedPolyMap _ f))=surfaceSzego d p hp (mixedPolyMap _ f)
  rw [szego_on_polynomials]
  exact Lp.ext (a.trans eq.symm)

theorem unique_szego (T:SpaceN (d+1) (ENNReal.ofReal p)→L[ℂ]SpaceN (d+1) (ENNReal.ofReal p))
    (agree:∀(x:SpaceN (d+1) (ENNReal.ofReal p))(y:L2 (d+1)),
      ((x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)]y)→
      (T x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)](SzegoSection.hardy _).starProjection y):
    T=surfaceSzego d p hp := by
  ext1 x
  refine (mixed_lp_dense (n:=d+1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).induction_on x (isClosed_eq T.continuous (surfaceSzego d p hp).continuous) ?_
  intro f
  have rep:= (mixed_class_rep (ENNReal.ofReal p) f).trans (mixed_class_rep 2 f).symm
  exact Lp.ext ((agree _ _ rep).trans (agrees_on_intersection d p hp _ _ rep).symm)

include hp in
theorem theorem_two_two :
    ∃ T:SpaceN (d+1) (ENNReal.ofReal p)→L[ℂ]SpaceN (d+1) (ENNReal.ofReal p),
      (∀x,‖T x‖≤(dimensionCost (d+1) p).toReal*‖x‖) ∧ (∀x,T (T x)=T x) ∧
      ∀(x:SpaceN (d+1) (ENNReal.ofReal p))(y:L2 (d+1)),
        ((x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)]y)→
        (T x:(Fin (d+1)→ℂ)→ℂ)=ᵐ[surface (d+1)](SzegoSection.hardy _).starProjection y :=
  ⟨surfaceSzego d p hp,szego_norm d p hp,szego_idempotent d p hp,agrees_on_intersection d p hp⟩
theorem published_theorem (n:ℕ)(hn:0<n)(p:ℝ)(hp:1<p):
    letI :Fact (1≤ENNReal.ofReal p):=⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
    ∃T:SpaceN n (ENNReal.ofReal p)→L[ℂ]SpaceN n (ENNReal.ofReal p),
      (∀x,‖T x‖≤(dimensionCost n p).toReal*‖x‖) ∧ (∀x,T (T x)=T x) ∧
      ∀(x:SpaceN n (ENNReal.ofReal p))(y:L2 n),
        ((x:(Fin n→ℂ)→ℂ)=ᵐ[surface n]y)→
        (T x:(Fin n→ℂ)→ℂ)=ᵐ[surface n](SzegoSection.hardy n).starProjection y := by
  letI :Fact (1≤ENNReal.ofReal p):=⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact theorem_two_two k p hp
end PolydiscSurface
