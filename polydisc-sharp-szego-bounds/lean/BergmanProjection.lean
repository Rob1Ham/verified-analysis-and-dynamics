import BergmanModes

noncomputable section
open Set MeasureTheory Filter Complex Function
open scoped ENNReal ComplexConjugate
namespace PolydiscBergman
open PolydiscMoments BidiscOrthogonality

abbrev DiskLp (P : ℝ≥0∞) := Lp ℂ P disk

theorem congr_input {f g:ℂ→ℂ} (h:f=ᵐ[disk] g) (z:ℂ) : bergman f z=bergman g z :=
  integral_congr_ae (h.mono fun _ hw=>congrArg (fun c=>complexKernel z _*c) hw)

theorem kernel_integrable {f:ℂ→ℂ} (hf:Integrable f disk) {z:ℂ} (hz:‖z‖<1) :
    Integrable (fun w=>complexKernel z w*f w) disk := by
  apply hf.bdd_mul (c:=Real.pi⁻¹*((1-‖z‖)^2)⁻¹)
  · exact (show Measurable (complexKernel z) by unfold complexKernel;fun_prop).aestronglyMeasurable
  filter_upwards [disk_support] with w hw
  have gap:1-‖z‖≤‖1-z*conj w‖:=by
    have e:=norm_sub_norm_le (1:ℂ) (z*conj w)
    rw [norm_one,norm_mul,RCLike.norm_conj] at e
    linarith [mul_le_of_le_one_right (norm_nonneg z) hw.le]
  unfold complexKernel
  rw [norm_mul,norm_inv,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (sq_pos_of_pos ((sub_pos.mpr hz).trans_le gap))
    (sq_pos_of_pos (sub_pos.mpr hz))).mpr (sq_le_sq₀ (sub_nonneg.mpr hz.le) (norm_nonneg _) |>.mpr gap))
    (inv_nonneg.mpr Real.pi_pos.le)

theorem output_mem {p:ℝ} (hp:1<p) (f:DiskLp (ENNReal.ofReal p)) :
    MemLp (bergman f) (ENNReal.ofReal p) disk :=
  (physical_lp_bound hp (Lp.stronglyMeasurable f).measurable).trans_lt <|
    ENNReal.mul_lt_top (by finiteness) (Lp.eLpNorm_lt_top f)

def output {p:ℝ} (hp:1<p) (f:DiskLp (ENNReal.ofReal p)) : DiskLp (ENNReal.ofReal p) :=
  (output_mem hp f).toLp _

theorem output_rep {p:ℝ} (hp:1<p) (f:DiskLp (ENNReal.ofReal p)) :
    (output hp f:ℂ→ℂ)=ᵐ[disk] bergman f := (output_mem hp f).coeFn_toLp

def diskOperator (p:ℝ) [Fact (1≤ENNReal.ofReal p)] (hp:1<p) :
    DiskLp (ENNReal.ofReal p) →L[ℂ] DiskLp (ENNReal.ofReal p) := by
  let L:DiskLp (ENNReal.ofReal p) →ₗ[ℂ] DiskLp (ENNReal.ofReal p) := {
    toFun := output hp
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [output_rep hp (f+g),output_rep hp f,output_rep hp g,Lp.coeFn_add (output hp f) (output hp g),disk_support] with z hz hf hg hout good
      rw [hz,hout,Pi.add_apply,hf,hg,congr_input (Lp.coeFn_add f g)]
      unfold bergman
      simp only [Pi.add_apply,mul_add]
      exact integral_add (kernel_integrable ((Lp.memLp f).integrable (Fact.out:1≤ENNReal.ofReal p)) good)
        (kernel_integrable ((Lp.memLp g).integrable (Fact.out:1≤ENNReal.ofReal p)) good)
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [output_rep hp (c • f),output_rep hp f,Lp.coeFn_smul c (output hp f)] with z hz hf hout
      change output hp (c • f) z=(c • output hp f : DiskLp (ENNReal.ofReal p)) z
      rw [hz,hout,Pi.smul_apply,hf,congr_input (Lp.coeFn_smul c f)]
      unfold bergman
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (complexKernel z _) c,integral_const_mul] }
  refine L.mkContinuous (4*(p+p/(p-1))) ?_
  intro f
  change ‖(output_mem hp f).toLp _‖≤_
  rw [Lp.norm_toLp,Lp.norm_def]
  have qpos:0≤p+p/(p-1):=add_nonneg (zero_lt_one.trans hp).le (div_nonneg (zero_lt_one.trans hp).le (sub_nonneg.mpr hp.le))
  have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top f)) (physical_lp_bound hp (Lp.stronglyMeasurable f).measurable)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal qpos,ENNReal.toReal_ofNat] using b

theorem disk_operator_rep {p:ℝ} [Fact (1≤ENNReal.ofReal p)] (hp:1<p) (f:DiskLp (ENNReal.ofReal p)) :
    (diskOperator p hp f:ℂ→ℂ)=ᵐ[disk] bergman f := output_rep hp f

theorem disk_operator_bound {p:ℝ} [Fact (1≤ENNReal.ofReal p)] (hp:1<p) (f:DiskLp (ENNReal.ofReal p)) :
    ‖diskOperator p hp f‖ ≤ (4*(p+p/(p-1)))*‖f‖ := by
  change ‖(output_mem hp f).toLp _‖≤_
  rw [Lp.norm_toLp,Lp.norm_def]
  have qpos:0≤p+p/(p-1):=add_nonneg (zero_lt_one.trans hp).le (div_nonneg (zero_lt_one.trans hp).le (sub_nonneg.mpr hp.le))
  have b:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (Lp.eLpNorm_ne_top f)) (physical_lp_bound hp (Lp.stronglyMeasurable f).measurable)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal qpos,ENNReal.toReal_ofNat] using b

end PolydiscBergman
