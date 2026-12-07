/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SurfaceMassOrder
import HeatMeans
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Set Real Filter MeasureTheory Metric CapCoordinates ConeSurface InnerProductSpace
open scoped Topology
namespace SpherePoisson

theorem symmetry {n:ℕ} (r:ℝ) (x y:S n) : kernel r x y=kernel r y x := by
  have sq : ‖r • (x:E n)-(y:E n)‖^2=‖r • (y:E n)-(x:E n)‖^2 := by
    simp only [norm_sub_sq_real,real_inner_smul_left,norm_smul,unit_norm,mul_one]
    rw [real_inner_comm (x:E n) (y:E n)]
  have eq : ‖r • (x:E n)-(y:E n)‖=‖r • (y:E n)-(x:E n)‖ := by
    nlinarith [norm_nonneg (r • (x:E n)-(y:E n)),norm_nonneg (r • (y:E n)-(x:E n))]
  simp only [kernel,eq]

theorem row_mass {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) (x:S n) :
    (∫y,kernel r x y ∂μ n)=1 := by
  simpa only [extension,mul_one] using
    (SphericalHarmonics.geometric_reproduction hn (h:=fun _ => (1:ℝ)) continuousOn_const (harmonicOnNhd_const 1) hr x)

theorem column_mass {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) (y:S n) :
    (∫x,kernel r x y ∂μ n)=1 := by
  simpa only [fun x => symmetry r x y] using row_mass hn hr y

theorem kernel_measurable {n:ℕ} (r:ℝ) :
    Measurable (fun p:S n × S n => kernel r p.1 p.2) := by
  unfold kernel
  fun_prop

theorem kernel_row_integrable {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) {f:S n→ℝ}
    (hf:Integrable f (μ n)) (x:S n) : Integrable (fun y => kernel r x y*f y) (μ n) := by
  let c := continuous_kernel hn hr x
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact hf.bdd_mul c.aestronglyMeasurable (Eventually.of_forall (fun y => hB y (mem_univ y)))

theorem normalized_column {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) (y:S n) (c:ℝ) :
    (∫x,‖kernel r x y*c‖ ∂μ n)=‖c‖ := by
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (positive_kernel hn hr _ _).le,
    integral_mul_const,column_mass hn hr,one_mul]

theorem product_integrable {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) {f:S n→ℝ}
    (hf:Integrable f (μ n)) :
    Integrable (fun p:S n × S n => kernel r p.1 p.2*f p.2) ((μ n).prod (μ n)) := by
  have meas : AEStronglyMeasurable (fun p:S n × S n => kernel r p.1 p.2*f p.2) ((μ n).prod (μ n)) := (kernel_measurable r).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  apply (integrable_prod_iff' meas).mpr
  constructor
  · apply Eventually.of_forall
    intro y
    have c := (continuous_kernel hn hr y).integrable_of_hasCompactSupport (μ:=μ n) (HasCompactSupport.of_compactSpace _)
    simpa only [fun x => symmetry r x y] using c.mul_const (f y)
  · simpa only [normalized_column hn hr] using hf.norm

theorem extension_integrable {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) {f:S n→ℝ}
    (hf:Integrable f (μ n)) : Integrable (extension f r) (μ n) :=
  (product_integrable hn hr hf).integral_prod_left

/-- Signed L¹ contraction for the actual radial Poisson integral, from row
positivity, column normalization and Fubini on the surface product. -/
theorem extension_contracts {n:ℕ} (hn:2≤n) {r:ℝ} (hr:r∈Ico 0 1) {f:S n→ℝ}
    (hf:Integrable f (μ n)) :
    (∫x,‖extension f r x‖ ∂μ n)≤∫x,‖f x‖ ∂μ n := by
  have prodI := product_integrable hn hr hf
  have cmp := integral_mono (extension_integrable hn hr hf).norm prodI.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm (fun y => kernel r x y*f y))
  apply cmp.trans_eq
  rw [integral_integral_swap (f:=fun x y => ‖kernel r x y*f y‖) prodI.norm]
  simp only [normalized_column hn hr]

end SpherePoisson
