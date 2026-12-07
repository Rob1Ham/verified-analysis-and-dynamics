import HolomorphicSeries
import SzegoEvaluation

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace HardySeries
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel SzegoSection

def factor (n:ℕ):ℝ:=((surface n) univ ^ (1/(2:ℝ≥0∞).toReal)).toReal

theorem mode_bound {n:ℕ} (j:Fin n→ℕ) : ‖mode j‖≤factor n := by
  have d:=difference_bound (mode j) (0:L2 n) (show (0:ℝ)≤1 by norm_num) (by
    filter_upwards [mode_ae j,Lp.coeFn_zero ℂ 2 (surface n),surface_support n] with v h e hv
    rw [h,e]
    simpa [multi, monomial] using poly_bound hv j)
  simpa [factor] using d

def moment {n:ℕ} (f:L2 n) (j:Fin n→ℕ):ℂ:=⟪mode j,f⟫_ℂ

theorem moment_bound {n:ℕ} (f:L2 n) (j:Fin n→ℕ) : ‖moment f j‖≤factor n*‖f‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mode_bound j) (norm_nonneg _))

def monomialTerm {n:ℕ} (f:L2 n) (j:Fin n→ℕ) (z:V n):ℂ:=((coefficient j:ℂ)*moment f j)*multi j z

def extension {n:ℕ} (f:L2 n) (z:V n) : ℂ:=∑' j,monomialTerm f j z

theorem majorant_mono {n:ℕ} {R:ℝ} (Rp:0≤R) {v:V n} (hv:∀i,‖v i‖≤R) (j:Fin n→ℕ) :
    majorant v j≤majorant (fun _:Fin n=>(R:ℂ)) j := by
  unfold majorant
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun i _=>by positivity)
  intro i _
  rw [Complex.norm_real,Real.norm_of_nonneg Rp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i) _) (by positivity)

theorem mono_bound {n:ℕ} (hn:0<n) (f:L2 n) (z:V n) (j:Fin n→ℕ) :
    ‖monomialTerm f j z‖≤(factor n*‖f‖)*majorant z j := by
  have B:=bound_term hn z j (v:=fun _=>1) (fun _=>by simp)
  have B':‖(coefficient j:ℂ)*multi j z‖≤majorant z j := by simpa [term,monomial,multi] using B
  have eq : monomialTerm f j z = moment f j*((coefficient j:ℂ)*multi j z) := by unfold monomialTerm;ring
  rw [eq,norm_mul]
  exact mul_le_mul (moment_bound f j) B' (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))

theorem extension_holomorphic {n:ℕ} (hn:0<n) (f:L2 n) : DifferentiableOn ℂ (extension f) (unit n) := by
  apply differentiable_sum (fun j=>(multi_diff j).const_mul _)
  intro R hR
  let w:V n:=fun _=>(R:ℂ)
  have hw:∀ i,‖w i‖<1:=fun i=>by simpa [w,Complex.norm_real,Real.norm_of_nonneg hR.1.le] using hR.2
  refine ⟨(fun j=>(factor n*‖f‖)*majorant w j),(summable_majorant hw).mul_left _,?_⟩
  intro j z hz
  have zv:∀ i,‖z i‖≤R:=by rwa [←pi_norm_le_iff_of_nonneg hR.1.le,←mem_closedBall_zero_iff]
  exact (mono_bound hn f z j).trans (mul_le_mul_of_nonneg_left (majorant_mono hR.1.le zv j)
    (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))

end HardySeries
