import FullAngularOperator
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

/-- The bound in normalized angular measure for the full compact kernel. -/
theorem full_angular_norm {p r:ℝ}(hp:1<p)(hr:r∈Ico 0 1){y:ℂ}(hy:‖y‖<1)
    {f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    eLpNorm (angularOperator r y f) (ENNReal.ofReal p) circleHaar≤
      ENNReal.ofReal (512*exponentLoss p/(Real.pi^2*‖1-y‖^2))*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  have pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  let c:ℂ:=1/(2*(Real.pi:ℂ)^2)
  have e:angularOperator r y f=c • (seriesMixture hr (hf.integrable pi) y:Angle→ℂ):=funext (actual_kernel hr hy (hf.integrable pi))
  have norm:‖c‖=1/(2*Real.pi^2):=by simp [c,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  rw [e,eLpNorm_const_smul,←ofReal_norm,norm]
  apply (mul_le_mul_of_nonneg_left (series_bound hp hr hy hf) (by positivity)).trans_eq
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)];congr 2;ring

/-- Change the arclength of the input variable back to the journal normalization. -/
def journalAngular (r:ℝ)(y:ℂ)(f:Angle→ℂ)(u:Angle):ℂ:=
  ∫a in -Real.pi..Real.pi,BidiscKernel.kernel ((r:ℂ)*fourier 1 (u-(a:Angle))) y*f (a:Angle)

theorem journal_angular_value (r:ℝ)(y:ℂ)(f:Angle→ℂ):
    journalAngular r y f=(2*Real.pi) • angularOperator r y f:=by
  funext u
  let T:=2*Real.pi
  have tp:0<T:=by dsimp [T];positivity
  have full:=AddCircle.intervalIntegral_preimage T (-Real.pi)
    (fun v:Angle=>BidiscKernel.kernel ((r:ℂ)*fourier 1 (u-v)) y*f v)
  rw [show -Real.pi+T=Real.pi by dsimp [T];ring] at full
  change (∫a in -Real.pi..Real.pi,BidiscKernel.kernel ((r:ℂ)*fourier 1 (u-(a:Angle))) y*f (a:Angle))=T • _
  rw [full]
  unfold angularOperator circleHaar
  rw [AddCircle.integral_haarAddCircle,smul_smul,mul_inv_cancel₀ tp.ne',one_smul]

theorem journal_angular_bound {p r : ℝ}(hp:1<p)(hr:r∈Ico 0 1){y:ℂ}(hy:‖y‖<1)
    {f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    eLpNorm (journalAngular r y f) (ENNReal.ofReal p) circleHaar≤
      ENNReal.ofReal (1024*exponentLoss p/(Real.pi*‖1-y‖^2))*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  rw [journal_angular_value,eLpNorm_const_smul,←ofReal_norm,Real.norm_of_nonneg (show 0≤2*Real.pi by positivity)]
  apply (mul_le_mul_of_nonneg_left (full_angular_norm hp hr hy hf) (by positivity)).trans_eq
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  have nz:‖1-y‖≠0:=norm_ne_zero_iff.mpr (by simpa using (safe_parameter (y:=y) hy (s:=1) ⟨by norm_num,le_rfl⟩))
  congr 2;field_simp [Real.pi_ne_zero,nz];ring

end CauchyLp
