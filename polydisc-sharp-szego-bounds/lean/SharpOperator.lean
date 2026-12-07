import SharpLp
import SurfaceProjection

/-!
# The operator-norm form of the lower bound

Any bounded operator on `L^p(σ)` that agrees with the orthogonal projection onto `H²` on
`L^p ∩ L²` has norm at least `(p-1)⁻²/(18432 e³)` for `1 < p ≤ 1.06`.  For the bounded extension
`CauchyLp.boundedSzego` constructed in the 1989 project this gives the two-sided estimate
`(p-1)⁻²/(18432 e³) ≤ ‖S‖_{L^p→L^p} ≤ 16384·(p/(p-1))²`.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ENNReal ComplexConjugate
namespace BidiscSharp
open ProductCauchy HardyDensity PolydiscMoments SzegoSection HardyFaces CauchyLp

section FixedP
variable (p:ℝ) [Fact (1≤ENNReal.ofReal p)]

/-- Every bounded extension of the Szegő projection to `L^p(σ)` has norm at least
`(p-1)⁻²/(18432 e³)`, `1 < p ≤ 1.06`. -/
theorem extension_norm_lower (hp:1<p) (hp':p≤1.06)
    (T:SurfaceLp (ENNReal.ofReal p)→L[ℂ]SurfaceLp (ENNReal.ofReal p))
    (ag:∀(x:SurfaceLp (ENNReal.ofReal p))(y:SurfaceLp 2),((x:BidiscPoint→ℂ)=ᵐ[surface 2] y)→
       (T x:BidiscPoint→ℂ)=ᵐ[surface 2] ((SzegoSection.hardy 2).starProjection y)) :
    sharpConst/(p-1)^2 ≤ ‖T‖ := by
  have hr := radius_nonneg hp
  have hr1 := radius_lt_one p
  have fin := test_Lp_finite hp
  have pos := test_Lp_pos hp
  have mem : MemLp (testDensity (radius p)) (ENNReal.ofReal p) (surface 2) := fin
  let x : SurfaceLp (ENNReal.ofReal p) := mem.toLp _
  have xy : (x:BidiscPoint→ℂ)=ᵐ[surface 2] datum (radius p) hr hr1 :=
    mem.coeFn_toLp.trans (datum_ae hr hr1).symm
  have Tx := ag x _ xy
  have nx : ‖x‖ = (eLpNorm (testDensity (radius p)) (ENNReal.ofReal p) (surface 2)).toReal :=
    Lp.norm_toLp _ mem
  have nT : ‖T x‖ = (eLpNorm ((SzegoSection.hardy 2).starProjection (datum (radius p) hr hr1))
      (ENNReal.ofReal p) (surface 2)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae Tx]
  have finS : eLpNorm ((SzegoSection.hardy 2).starProjection (datum (radius p) hr hr1))
      (ENNReal.ofReal p) (surface 2) ≠ ⊤ := by
    rw [←eLpNorm_congr_ae Tx]
    exact Lp.eLpNorm_ne_top (T x)
  have c0 : 0≤sharpConst/(p-1)^2 := by
    have := sharpConst_pos
    positivity
  have h1 := ENNReal.toReal_mono finS (projection_Lp_lower hp hp')
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal c0,←nx,←nT] at h1
  have xpos : 0<‖x‖ := by
    rw [nx]
    exact ENNReal.toReal_pos pos.ne' fin.ne
  exact le_of_mul_le_mul_right (h1.trans (T.le_opNorm x)) xpos

/-- **Two-sided sharpness on the bidisc near `p = 1`.**  For `1 < p ≤ 1.06` the norm of the Szegő projection
on `L^p` of the full boundary of the bidisc is comparable to `(p-1)⁻²`. -/
theorem szego_norm_two_sided (hp:1<p) (hp':p≤1.06) :
    sharpConst/(p-1)^2 ≤ ‖boundedSzego p hp‖ ∧ ‖boundedSzego p hp‖ ≤ 16384*(p/(p-1))^2 := by
  refine ⟨extension_norm_lower p hp hp' _ (agrees_with_orthogonal p hp),?_⟩
  have pm : 0<p-1 := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h := bounded_szego_norm p hp x
  have le : p≤p/(p-1) := by
    rw [le_div_iff₀ pm]
    nlinarith
  rwa [cost_as_max hp,max_eq_right le] at h

end FixedP
end BidiscSharp
