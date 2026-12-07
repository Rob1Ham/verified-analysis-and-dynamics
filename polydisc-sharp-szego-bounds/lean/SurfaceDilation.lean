import KernelSeries

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace HardyDilation
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries

theorem extension_pairing {n:ℕ} (hn:0<n) (f:L2 n) {z:V n} (hz:∀i,‖z i‖<1) :
    extension f z=⟪reprKernel hn hz,f⟫_ℂ := (term_hasSum hn f hz).tsum_eq

def majorSum {n:ℕ} (r:ℝ):ℝ:=∑' j,majorant (fun _:Fin n=>(r:ℂ)) j

theorem radius_bound {n:ℕ} (hn:0<n) (f:L2 n) {r:ℝ} (hr:r∈Ioo 0 1) {z:V n}
    (hz:∀ i,‖z i‖≤r) : ‖extension f z‖≤(factor n*‖f‖)*majorSum (n:=n) r := by
  let w:V n:=fun _=>(r:ℂ)
  have hw:∀i,‖w i‖<1:=fun i=>by simpa [w,Complex.norm_real,Real.norm_of_nonneg hr.1.le] using hr.2
  let C:=factor n*‖f‖
  have c0:0≤C:=mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have ub (j):‖monomialTerm f j z‖≤C*majorant w j:= (mono_bound hn f z j).trans
    (mul_le_mul_of_nonneg_left (majorant_mono hr.1.le hz j) c0)
  have su:Summable (fun j=>C*majorant w j):=(summable_majorant hw).mul_left _
  have abs:Summable (fun j=>‖monomialTerm f j z‖):=su.of_nonneg_of_le (fun _=>norm_nonneg _) ub
  exact (norm_tsum_le_tsum_norm abs).trans ((abs.tsum_le_tsum ub su).trans_eq (tsum_mul_left ..))

theorem contract_coords {n:ℕ} {r:ℝ} (hr:0≤r) {v:V n} (hv:∀i,‖v i‖≤1) :
    ∀i,‖((r:ℂ) • v) i‖≤r := by
  intro i
  change ‖(r:ℂ)*v i‖≤r
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr (hv i)

theorem dilated_mem {n:ℕ} (hn:0<n) (f:L2 n) {r:ℝ} (hr:r∈Ioo 0 1) :
    MemLp (radial (extension f) r) 2 (surface n) := by
  have measurable:Measurable (extension f):=Measurable.tsum (fun j=>((multi_diff j).continuous.const_mul _).measurable)
  apply MemLp.of_bound ((measurable.comp (show Continuous (fun v:V n=>(r:ℂ) • v) by fun_prop).measurable).aestronglyMeasurable)
    ((factor n*‖f‖)*majorSum (n:=n) r)
  filter_upwards [surface_support n] with v hv
  exact radius_bound hn f hr (contract_coords hr.1.le hv)

def dilation {n:ℕ} (hn:0<n) (r:ℝ) (f:L2 n):L2 n:=
  if h:r∈Ioo 0 1 then (dilated_mem hn f h).toLp _ else 0

theorem dilation_ae {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) (f:L2 n) :
    (dilation hn r f:V n→ℂ)=ᵐ[surface n] radial (extension f) r := by
  rw [dilation,dif_pos hr]
  exact MemLp.coeFn_toLp _

theorem dilation_control {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) (f g:L2 n) :
    ‖dilation hn r f-dilation hn r g‖≤(factor n*majorSum (n:=n) r*factor n)*‖f-g‖ := by
  have m0:0≤majorSum (n:=n) r:=tsum_nonneg (fun j=>by unfold majorant;positivity)
  let δ:=factor n*‖f-g‖*majorSum (n:=n) r
  have dp:0≤δ:=mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) m0
  have ae:∀ᵐ v ∂surface n,‖dilation hn r f v-dilation hn r g v‖≤δ := by
    filter_upwards [dilation_ae hn hr f,dilation_ae hn hr g,surface_support n] with v hf hg hv
    rw [hf,hg]
    let z:V n:=(r:ℂ) • v
    have zr:∀i,‖z i‖≤r:=contract_coords hr.1.le hv
    have zi:∀i,‖z i‖<1:=fun i=>(zr i).trans_lt hr.2
    change ‖extension f z-extension g z‖≤δ
    rw [extension_pairing hn f zi,extension_pairing hn g zi,←inner_sub_right,←extension_pairing hn (f-g) zi]
    exact radius_bound hn (f-g) hr zr
  refine (difference_bound _ _ dp ae).trans_eq ?_
  change δ*factor n=_
  unfold δ;ring

theorem dilation_continuous {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) : Continuous (dilation hn r) := by
  apply LipschitzWith.continuous (K:=Real.toNNReal (factor n*majorSum (n:=n) r*factor n))
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm]
  exact (dilation_control hn hr f g).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

end HardyDilation
