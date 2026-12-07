import SurfaceDilation

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace HardyDilation
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection HardySeries

theorem dilation_polynomial {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    dilation hn r (polyLift s c)=polyLift s (weighted c r) := by
  apply Lp.ext
  filter_upwards [dilation_ae hn hr (polyLift s c),polynomial_lift s (weighted c r),surface_support n] with z hd hp hz
  change dilation hn r (polyLift s c) z=(∑ i∈s,weighted c r i • mode i) z
  rw [hd,hp]
  let v:V n:=(r:ℂ) • z
  have small:∀ i,‖v i‖<1:=fun i=>(contract_coords hr.1.le hz i).trans_lt hr.2
  change extension (polyLift s c) v=_
  rw [extension_pairing hn (polyLift s c) small,polyLift,polynomial_pairing hn small]
  exact Finset.sum_congr rfl (fun j _=>by change c j*radial (multi j) r z=_;rw [radial_multi];unfold weighted;ring)

theorem norm_dilation {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) {f:L2 n} (hf:f∈hardy n) :
    ‖dilation hn r f‖≤‖f‖ := by
  have hc:f∈closure (polynomials n):= by
    have eq := (closed_trace_space (n:=n)).trans closure_trace_eq
    exact eq ▸ hf
  let Z:Set (L2 n):={g | ‖dilation hn r g‖≤‖g‖}
  have cl:IsClosed Z:=isClosed_le (dilation_continuous hn hr).norm continuous_norm
  apply (closure_minimal _ cl) hc
  rintro g ⟨s,c,h⟩
  have eg:g=polyLift s c:=Lp.ext (h.trans (polynomial_lift s c).symm)
  change ‖dilation hn r g‖≤‖g‖
  rw [eg,dilation_polynomial hn hr]
  exact polynomial_contraction s c ⟨hr.1.le,hr.2.le⟩

theorem dilation_sub {n:ℕ} (hn:0<n) {r:ℝ} (hr:r∈Ioo 0 1) (f g:L2 n) :
    dilation hn r (f-g)=dilation hn r f-dilation hn r g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (dilation hn r f) (dilation hn r g),dilation_ae hn hr (f-g),
    dilation_ae hn hr f,dilation_ae hn hr g,surface_support n] with z hs hd hf hg hz
  rw [hs,Pi.sub_apply,hd,hf,hg]
  let v:V n:=(r:ℂ) • z
  have small:∀ i,‖v i‖<1:=fun i=>(contract_coords hr.1.le hz i).trans_lt hr.2
  change extension (f-g) v=extension f v-extension g v
  rw [extension_pairing hn (f-g) small,extension_pairing hn f small,extension_pairing hn g small,inner_sub_right]

theorem radial_convergence {n:ℕ} (hn:0<n) {f:L2 n} (hf:f∈hardy n) :
    Tendsto (fun r=>dilation hn r f) (𝓝[<] 1) (𝓝 f) := by
  have hc:f∈closure (polynomials n):= by
    have eq := (closed_trace_space (n:=n)).trans closure_trace_eq
    exact eq ▸ hf
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨p,hp,distp⟩:=Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
  have hpH:p∈hardy n := trace_mem (polynomial_isTrace hp)
  obtain ⟨s,c,eq⟩:=hp
  have lift:p=polyLift s c:=Lp.ext (eq.trans (polynomial_lift s c).symm)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),
    Metric.tendsto_nhds.mp (polynomial_limit s c) (ε/3) (by positivity)] with r hr near
  have dp:dist (dilation hn r f) (dilation hn r p)≤dist f p := by
    rw [dist_eq_norm,dist_eq_norm,←dilation_sub hn hr]
    exact norm_dilation hn hr ((hardy n).sub_mem hf hpH)
  have near':dist (dilation hn r p) p<ε/3:=by rw [lift,dilation_polynomial hn hr];exact near
  have tr:=dist_triangle (dilation hn r f) (dilation hn r p) f
  have tr':=dist_triangle (dilation hn r p) p f
  rw [dist_comm p f] at tr'
  linarith

theorem isTrace_iff {n:ℕ} (hn:0<n) (f:L2 n) : IsRadialTrace f ↔ f∈hardy n := by
  refine ⟨trace_mem,fun hf=>?_⟩
  exact ⟨extension f,fun r=>dilation hn r f,extension_holomorphic hn f,
    fun _ hr=>dilation_ae hn hr f,radial_convergence hn hf⟩

theorem projection_trace {n:ℕ} (hn:0<n) (f:L2 n) : IsRadialTrace ((hardy n).starProjection f) :=
  (isTrace_iff hn _).mpr ((hardy n).orthogonalProjectionOnto f).property

theorem projection_radial_limit {n:ℕ} (hn:0<n) (f:L2 n) :
    Tendsto (fun r=>dilation hn r f) (𝓝[<] 1) (𝓝 ((hardy n).starProjection f)) := by
  have projmem:(hardy n).starProjection f∈hardy n := ((hardy n).orthogonalProjectionOnto f).property
  apply (radial_convergence hn projmem).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
  apply Lp.ext
  filter_upwards [dilation_ae hn hr f,dilation_ae hn hr ((hardy n).starProjection f),surface_support n] with v hf hp hv
  rw [hf,hp]
  let z:V n:=(r:ℂ) • v
  have hz:∀ i,‖z i‖<1:=fun i=>(contract_coords hr.1.le hv i).trans_lt hr.2
  change extension ((hardy n).starProjection f) z=extension f z
  rw [integral_extension hn _ hz,integral_extension hn _ hz]
  exact (evaluates_projection hn hz f).symm

end HardyDilation
