import ComplexCauchy
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem hermitian_kernel (r:ℝ)(u v:Angle):
    poleKernel ((r:ℂ)*fourier 1 u) v=conj (poleKernel ((r:ℂ)*fourier 1 v) u):=by
  unfold poleKernel character;rw [fourier_neg,fourier_neg];simp only [map_inv₀,map_sub,map_one,map_mul,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply,RCLike.conj_conj]
  ring

theorem kernel_pairing {f h:Angle→ℂ}(fi:Integrable f circleHaar)(hi:Integrable h circleHaar)
    {r:ℝ}(hr:r∈Ico 0 1):
    (∫u,smoothed r f u*conj (h u) ∂circleHaar)=(∫v,f v*conj (smoothed r h v) ∂circleHaar):=by
  let Z(u:Angle):=(r:ℂ)*fourier 1 u
  let A(v:Angle × Angle):=poleKernel (Z v.1) v.2*(conj (h v.1)*f v.2)
  have cm:Integrable (fun u=>conj (h u)) circleHaar:=Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
  have i0:=cm.mul_prod fi
  have i:Integrable A (circleHaar.prod circleHaar):=by
    have mk:Measurable (fun v:Angle × Angle=>poleKernel (Z v.1) v.2):=by unfold poleKernel Z character;fun_prop
    apply i0.bdd_mul mk.aestronglyMeasurable (c:=(1-r)⁻¹)
    filter_upwards with v;unfold poleKernel;rw [norm_inv]
    have zu:‖Z v.1‖=r:=by simp [Z,norm_mul,Circle.norm_coe,Real.norm_of_nonneg hr.1]
    have den:=lower_pole (z:=Z v.1) v.2
    rw [zu] at den;exact (inv_le_inv₀ ((sub_pos.mpr hr.2).trans_le den) (sub_pos.mpr hr.2)).mpr den
  calc _ = ∫u,∫v,A (u,v) ∂circleHaar ∂circleHaar:=by
         apply integral_congr_ae;filter_upwards with u;rw [smoothed,integralAt,←integral_mul_const]
         apply integral_congr_ae;filter_upwards with v;unfold A Z;ring
       _ = ∫v,∫u,A (u,v) ∂circleHaar ∂circleHaar:=integral_integral_swap i
       _ = _:=by
         apply integral_congr_ae;filter_upwards with v
         rw [smoothed,integralAt,←integral_conj,←integral_const_mul]
         apply integral_congr_ae;filter_upwards with u
         unfold A Z;rw [hermitian_kernel r u v,map_mul];ring

end CauchyLp
