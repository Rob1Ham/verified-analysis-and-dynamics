import NormalKernel
import BidiscBridge
import SeriesKernel
noncomputable section
open Set Complex MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace OriginalFace
open PolydiscMoments

theorem kernel_as_pair {z v:Fin 2→ℂ}
    (first:‖z 0*conj (v 0)‖<1)(second:‖z 1*conj (v 1)‖<1):
    PolydiscKernel.kernel z v=BidiscKernel.kernel (z 0*conj (v 0)) (z 1*conj (v 1)):=by
  have s:=BidiscSeries.printed_series first second
  have a:HasSum (fun j:Fin 2→ℕ=>(1/(2*(Real.pi:ℂ)^2))*
       (BidiscSeries.weighted (z 0*conj (v 0)) (j 0)*BidiscSeries.weighted (z 1*conj (v 1)) (j 1)/
        ((j 0:ℂ)+j 1+2))) (BidiscKernel.kernel (z 0*conj (v 0)) (z 1*conj (v 1))):=
    (finTwoArrowEquiv ℕ).hasSum_iff.mpr s
  unfold PolydiscKernel.kernel
  apply HasSum.tsum_eq
  apply a.congr_fun
  intro j
  unfold PolydiscKernel.term PolydiscKernel.coefficient monomial BidiscSeries.weighted
  simp only [Fin.prod_univ_two,Fin.sum_univ_two,map_mul,map_pow,mul_pow]
  push_cast
  have p:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have h:((j 0:ℂ)+j 1+2)≠0:=by exact_mod_cast (show (j 0:ℝ)+j 1+2≠0 by positivity)
  rw [show ((j 0:ℂ)+1)+((j 1:ℂ)+1)=(j 0:ℂ)+j 1+2 by ring]
  field_simp [p,h] <;> ring

theorem interior_pair {z:Fin 2→ℂ}(inside:∀i,‖z i‖<1)(F:(ℂ × ℂ)→ℂ):
    (∫v,PolydiscKernel.kernel z v*F (HardyFaces.coords v) ∂surface 2)=
    ∫w,BidiscKernel.kernel (z 0*conj w.1) (z 1*conj w.2)*F w ∂BidiscNormalization.surface:=by
  rw [←HardyFaces.two_surface.integral_comp']
  apply integral_congr_ae
  filter_upwards [PolydiscKernel.surface_support 2] with v hv
  have b(i:Fin 2):‖z i*conj (v i)‖<1:=by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans_lt (inside i)
  rw [kernel_as_pair (b 0) (b 1)]
  rfl

theorem regular_face_limit (f:HardyDensity.L2 2):
    ∀ᵐ z ∂face (0:Fin 2),Tendsto
     (fun r:ℝ=>∫w,BidiscKernel.kernel (((r:ℂ)*z 0)*conj w.1) (z 1*conj w.2)*
          f (HardyFaces.coords.symm w) ∂BidiscNormalization.surface)
      (𝓝[<] 1) (𝓝 (((SzegoSection.hardy 2).starProjection f) z)):=by
  filter_upwards [NormalFace.face_limit (0:Fin 2) f,NormalFace.ae_regular (0:Fin 2)] with z hz reg
  apply hz.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
  have iz:=NormalFace.points_inside hr reg
  rw [HardySeries.integral_extension (by decide) f iz]
  have trans:=interior_pair iz (fun w=>f (HardyFaces.coords.symm w))
  simpa [NormalFace.point] using trans

end OriginalFace
