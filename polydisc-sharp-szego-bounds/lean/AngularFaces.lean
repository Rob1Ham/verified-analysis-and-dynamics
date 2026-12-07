import FaceRotation

set_option maxHeartbeats 800000
noncomputable section
open Set MeasureTheory Filter Complex Function Metric
open scoped ENNReal
namespace PolydiscSurface
open CauchyLp PositiveBidisc PolydiscMoments PolydiscAngular
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem face_rotation_average {n:ℕ} (h:Fin n) {G:(Fin n→ℂ)→ℝ≥0∞} (mg:Measurable G) :
    (∫⁻ z,(∫⁻ t,G (torusRotate t z) ∂angularHaar (Fin n)) ∂face h)=∫⁻ z,G z ∂face h := by
  have r:Continuous (fun q:(Fin n→ℂ) × AngularTorus (Fin n)=>torusRotate q.2 q.1) := by
    unfold torusRotate rotate
    exact continuous_pi (fun i=>((fourier 1).continuous.comp ((continuous_apply i).comp continuous_snd)).mul ((continuous_apply i).comp continuous_fst))
  rw [lintegral_lintegral_swap (f:=fun z t=>G (torusRotate t z)) (mg.comp r.measurable).aemeasurable]
  have same (t:AngularTorus (Fin n)) :(∫⁻ z,G (torusRotate t z) ∂face h)=∫⁻ z,G z ∂face h :=
    (rotate_face h t).lintegral_comp mg
  simp [same]

theorem physical_poly_meas {n:ℕ} {I:Type*} (s:Finset I) (j:I→Fin n→ℕ) (c:I→ℂ) :
    Measurable (physicalPoly s j c) := by unfold physicalPoly PolydiscMoments.monomial;fun_prop

theorem angular_moment {d:Type*} [Fintype d] {p:ℝ} (hp:0<p) [Fact (1≤ENNReal.ofReal p)]
    (f:C(AngularTorus d,ℂ)) :
    ‖torusClass (ENNReal.ofReal p) f‖ₑ^p = ∫⁻ t,‖f t‖ₑ^p ∂angularHaar d := by
  have rep:(torusClass (ENNReal.ofReal p) f : AngularTorus d→ℂ)=ᵐ[angularHaar d] f :=
    ContinuousMap.coeFn_toLp (p:=ENNReal.ofReal p) (𝕜:=ℂ) _ f
  rw [Lp.eNorm_def,eLpNorm_congr_ae rep,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,
    ←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]

theorem weighted_torus_power {d:ℕ} {I:Type*} {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)]
    (s:Finset I) (j:I→Axes d→ℕ) (D:I→ℂ) :
    let J:=fun i l=>(j i l:ℤ)
    let E:=fun i=>(ratio (j i):ℂ)*D i
    (∫⁻ t,‖polynomial s J E t‖ₑ^p ∂angularHaar (Axes d)) ≤
      ENNReal.ofReal (32*exponentLoss p)^p*(∫⁻ t,‖polynomial s J D t‖ₑ^p ∂angularHaar (Axes d)) := by
  dsimp only
  have C:0≤32*exponentLoss p:=mul_nonneg (by norm_num) (loss_pos hp).le
  have b:=ENNReal.ofReal_le_ofReal (ratio_norm hp s j D)
  rw [ENNReal.ofReal_mul C,ofReal_norm,ofReal_norm] at b
  have rc:=ENNReal.rpow_le_rpow b (zero_lt_one.trans hp).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hp).le,angular_moment (zero_lt_one.trans hp),
    angular_moment (zero_lt_one.trans hp)] at rc
  exact rc

theorem fixed_orbit_bound {d:ℕ} {I:Type*} {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)]
    (s:Finset I) (j:I→Axes d→ℕ) (c:I→ℂ) (z:Axes d→ℂ) :
    (∫⁻ t,‖physicalPoly s j (fun i=>(ratio (j i):ℂ)*c i) (torusRotate t z)‖ₑ^p ∂angularHaar (Axes d)) ≤
    ENNReal.ofReal (32*exponentLoss p)^p*(∫⁻ t,‖physicalPoly s j c (torusRotate t z)‖ₑ^p ∂angularHaar (Axes d)) := by
  simp_rw [orbit_poly,mul_assoc]
  exact weighted_torus_power hp s j (fun i=>c i*PolydiscMoments.monomial (j i) z)

theorem face_ratio_bound {d:ℕ} {I:Type*} {p:ℝ} (hp:1<p) [Fact (1≤ENNReal.ofReal p)] (h:Axes d)
    (s:Finset I) (j:I→Axes d→ℕ) (c:I→ℂ) :
    eLpNorm (physicalPoly s j (fun i=>(ratio (j i):ℂ)*c i)) (ENNReal.ofReal p) (face h) ≤
      ENNReal.ofReal (32*exponentLoss p)*eLpNorm (physicalPoly s j c) (ENNReal.ofReal p) (face h) := by
  let q:=fun i=>(ratio (j i):ℂ)*c i
  have pos:0<p:=zero_lt_one.trans hp
  have fmeas(c:I→ℂ) : Measurable (fun z=>‖physicalPoly s j c z‖ₑ^p):=(physical_poly_meas s j c).eNorm.pow_const p
  have av(c:I→ℂ): (∫⁻ z,(∫⁻ t,‖physicalPoly s j c (torusRotate t z)‖ₑ^p ∂angularHaar (Axes d)) ∂face h)=∫⁻ z,‖physicalPoly s j c z‖ₑ^p ∂face h :=
    face_rotation_average h (G:=fun z=>‖physicalPoly s j c z‖ₑ^p) (fmeas c)
  have cfin:(ENNReal.ofReal (32*exponentLoss p))^p≠∞ := (ENNReal.rpow_lt_top_of_nonneg pos.le ENNReal.ofReal_ne_top).ne
  have both:=lintegral_mono (μ:=face h) (fixed_orbit_bound hp s j c)
  rw [lintegral_const_mul' _ _ cfin,av,av] at both
  have raised:=ENNReal.rpow_le_rpow both (one_div_nonneg.mpr pos.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top (physical_poly_meas s j q).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top (physical_poly_meas s j c).aestronglyMeasurable,
    ENNReal.toReal_ofReal pos.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr pos.le),←ENNReal.rpow_mul,mul_one_div_cancel pos.ne',ENNReal.rpow_one] at raised
  exact raised

end PolydiscSurface
