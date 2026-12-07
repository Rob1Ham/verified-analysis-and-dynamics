import SurfaceRepresentatives
import Mathlib.MeasureTheory.Function.LpSpace.Complete
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ENNReal Interval ComplexConjugate
namespace CauchyLp
open PositiveBidisc HardyFaces PolydiscMoments
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem oriented_boundary_limit (i:Fin 2)(f:HardyDensity.L2 2)(F:ℂ × ℂ→ℂ)
    (rep:(F ∘coords)=ᵐ[surface 2] f):
    ∀ᵐ z∂face i,Tendsto (fun r:ℝ=>orientedIntegral i (1-r) F (coords z)) (𝓝[<] 1)
      (𝓝 (((SzegoSection.hardy 2).starProjection f) z)):=by
  filter_upwards [NormalFace.face_limit i f,NormalFace.ae_regular i] with z h reg
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
  have inside:=NormalFace.points_inside hr reg
  rw [HardySeries.integral_extension (by decide) f inside,oriented_as_integral]
  rw [show (1-(1-r))=r by ring,←OriginalFace.interior_pair inside F]
  apply integral_congr_ae
  filter_upwards [rep] with v hv
  exact congrArg (_*·) hv.symm

theorem projected_face_bound (i:Fin 2){p:ℝ}(hp:1<p)(f:HardyDensity.L2 2)
    {F:ℂ × ℂ→ℂ}(cf:Continuous F)(rep:(F ∘coords)=ᵐ[surface 2] f):
    eLpNorm ((SzegoSection.hardy 2).starProjection f) (ENNReal.ofReal p) (face i)≤
      ENNReal.ofReal (8192*exponentLoss p*(p+p/(p-1)))*eLpNorm f (ENNReal.ofReal p) (surface 2):=by
  let g(r:ℝ):=orientedIntegral i (1-r) F ∘coords
  have b:∀ᶠ r in 𝓝[<] (1:ℝ),eLpNorm (g r) (ENNReal.ofReal p) (face i)≤
      ENNReal.ofReal (8192*exponentLoss p*(p+p/(p-1)))*eLpNorm F (ENNReal.ofReal p) BidiscNormalization.surface:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    exact normal_surface_estimate i ⟨by linarith [hr.2],by linarith [hr.1]⟩ hp cf
  have hm(r:ℝ):AEStronglyMeasurable (g r) (face i):=((oriented_integral_meas i (1-r) cf.measurable).comp coords.measurable).aestronglyMeasurable
  have lim:=oriented_boundary_limit i f F rep
  have h:=Lp.eLpNorm_le_of_ae_tendsto b hm (Lp.stronglyMeasurable ((SzegoSection.hardy 2).starProjection f)).aestronglyMeasurable lim
  rwa [←eLpNorm_comp_measurePreserving cf.measurable.aestronglyMeasurable two_surface,eLpNorm_congr_ae rep] at h

theorem surface_norm_subadditive {p:ℝ}(hp:1<p)(g:(Fin 2→ℂ)→ℂ)(hg:Measurable g):
    eLpNorm g (ENNReal.ofReal p) (surface 2)≤eLpNorm g (ENNReal.ofReal p) (face 0)+eLpNorm g (ENNReal.ofReal p) (face 1):=by
  have pp:0<p:=by linarith
  have form(μ:Measure (Fin 2→ℂ)):eLpNorm g (ENNReal.ofReal p) μ=(∫⁻x,‖g x‖ₑ^p ∂μ)^p⁻¹:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr pp) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,ENNReal.toReal_ofReal pp.le,one_div]
  rw [form,form,form,surface,Fin.sum_univ_two,lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.mpr pp.le) (inv_le_one_of_one_le₀ hp.le)

theorem continuous_datum_projection_bound {p:ℝ}(hp:1<p)(f:HardyDensity.L2 2)
    {F:ℂ × ℂ→ℂ}(cf:Continuous F)(rep:(F ∘coords)=ᵐ[surface 2] f):
    eLpNorm ((SzegoSection.hardy 2).starProjection f) (ENNReal.ofReal p) (surface 2)≤
      ENNReal.ofReal (16384*exponentLoss p*(p+p/(p-1)))*eLpNorm f (ENNReal.ofReal p) (surface 2):=by
  have h:=add_le_add (projected_face_bound 0 hp f cf rep) (projected_face_bound 1 hp f cf rep)
  have en:=loss_pos hp
  have cn:0≤8192*exponentLoss p*(p+p/(p-1)):=by positivity
  apply (surface_norm_subadditive hp _ (Lp.stronglyMeasurable ((SzegoSection.hardy 2).starProjection f)).measurable).trans
  rw [←add_mul,←ENNReal.ofReal_add cn cn] at h
  convert h using 3 <;> ring

end CauchyLp
