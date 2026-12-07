import SurfaceInclusion
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CauchyLp
open PositiveBidisc PolydiscMoments

theorem cost_as_max {p:ℝ}(hp:1<p):projectionCost p=16384*(max p (p/(p-1)))^2:=by
  have h:0<p-1:=sub_pos.mpr hp
  have pp:0<p:=by linarith
  unfold projectionCost exponentLoss
  rcases le_total p 2 with lo|hi
  · have a:p-1≤1/(p-1):=(le_div_iff₀ h).mpr (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr lo)])
    have b:p≤p/(p-1):=(le_div_iff₀ h).mpr (by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr lo)])
    rw [max_eq_left a,max_eq_right b];field_simp;ring
  · have a:1/(p-1)≤p-1:=(div_le_iff₀ h).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) h.le])
    have b:p/(p-1)≤p:=(div_le_iff₀ h).mpr (by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr hi)])
    rw [max_eq_right a,max_eq_left b];field_simp;ring

section FixedP
variable (p:ℝ)[Fact (1≤ENNReal.ofReal p)](hp:1<p)

theorem agrees_with_orthogonal (x:SurfaceLp (ENNReal.ofReal p))(y:SurfaceLp 2)
    (xy:(x:BidiscPoint→ℂ)=ᵐ[surface 2] y):
    (boundedSzego p hp x:BidiscPoint→ℂ)=ᵐ[surface 2] ((SzegoSection.hardy 2).starProjection y):=by
  obtain ⟨g,gp,g2⟩:=common_exponent_approximation ENNReal.ofReal_ne_top x y xy
  let z:=fun n=>projectedDatum (g n)
  let w:=fun n=>boundedSzego p hp (classOf (ENNReal.ofReal p) (g n))
  have eq(n:ℕ):(w n:BidiscPoint→ℂ)=ᵐ[surface 2] z n:=by
    unfold w;rw [bounded_szego_apply];exact (projected_datum_mem hp (g n)).coeFn_toLp
  have pl:Tendsto w atTop (𝓝 (boundedSzego p hp x)):=((boundedSzego p hp).continuous.tendsto x).comp gp
  have sl:Tendsto z atTop (𝓝 ((SzegoSection.hardy 2).starProjection y)):=((SzegoSection.hardy 2).starProjection.continuous.tendsto y).comp g2
  exact tendstoInMeasure_ae_unique (TendstoInMeasure.congr_left eq (tendstoInMeasure_of_tendsto_Lp pl)) (tendstoInMeasure_of_tendsto_Lp sl)

theorem projection_idempotent (x:SurfaceLp (ENNReal.ofReal p)):
    boundedSzego p hp (boundedSzego p hp x)=boundedSzego p hp x:=by
  let S:=boundedSzego p hp
  have c:Continuous S:=(boundedSzego p hp).continuous
  refine (continuous_dense p).induction_on x (isClosed_eq (c.comp c) c) ?_
  intro f
  let w:=onContinuous p hp f
  have eq:(w:BidiscPoint→ℂ)=ᵐ[surface 2] projectedDatum f:=(projected_datum_mem hp f).coeFn_toLp
  have a:=agrees_with_orthogonal p hp w (projectedDatum f) eq
  have fix: (SzegoSection.hardy 2).starProjection (projectedDatum f)=projectedDatum f:=
    Submodule.starProjection_eq_self_iff.mpr ((SzegoSection.hardy 2).orthogonalProjectionOnto (classOf 2 f)).property
  rw [fix] at a
  change boundedSzego p hp (boundedSzego p hp (classOf (ENNReal.ofReal p) f))=boundedSzego p hp (classOf (ENNReal.ofReal p) f)
  rw [bounded_szego_apply]
  exact Lp.ext (a.trans eq.symm)

theorem unique_extension (T:SurfaceLp (ENNReal.ofReal p)→L[ℂ]SurfaceLp (ENNReal.ofReal p))
    (ag:∀(x:SurfaceLp (ENNReal.ofReal p))(y:SurfaceLp 2),((x:BidiscPoint→ℂ)=ᵐ[surface 2] y)→
       (T x:BidiscPoint→ℂ)=ᵐ[surface 2] ((SzegoSection.hardy 2).starProjection y)):
    T=boundedSzego p hp:=by
  ext1 x
  refine (continuous_dense p).induction_on x (isClosed_eq T.continuous (boundedSzego p hp).continuous) ?_
  intro f
  have rep:((classOf (ENNReal.ofReal p) f):BidiscPoint→ℂ)=ᵐ[surface 2] classOf 2 f:=(class_rep _ f).trans (class_rep 2 f).symm
  exact Lp.ext ((ag _ _ rep).trans (agrees_with_orthogonal p hp _ _ rep).symm)

include hp in
theorem full_surface_projection :
    ∃S:SurfaceLp (ENNReal.ofReal p)→L[ℂ]SurfaceLp (ENNReal.ofReal p),
      (∀x,‖S x‖≤(16384*(max p (p/(p-1)))^2)*‖x‖) ∧
      (∀x,S (S x)=S x) ∧
      ∀(x:SurfaceLp (ENNReal.ofReal p))(y:SurfaceLp 2),((x:BidiscPoint→ℂ)=ᵐ[surface 2] y)→
        (S x:BidiscPoint→ℂ)=ᵐ[surface 2] ((SzegoSection.hardy 2).starProjection y):=by
  refine ⟨boundedSzego p hp,?_,projection_idempotent p hp,agrees_with_orthogonal p hp⟩
  intro x;rw [←cost_as_max hp];exact bounded_szego_norm p hp x

end FixedP
end CauchyLp
