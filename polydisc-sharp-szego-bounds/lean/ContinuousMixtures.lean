import CauchyAllExponents
import KernelVariation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
open scoped ENNReal Interval
namespace CauchyLp
set_option maxHeartbeats 1000000
open PositiveBidisc
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

def clamp (s:ℝ):ℝ:=max 0 (min 1 s)
theorem clamp_range(s:ℝ):clamp s∈Icc 0 1:=⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
theorem clamp_eq {s:ℝ}(hs:s∈Icc 0 1):clamp s=s:=by simp [clamp,min_eq_right hs.2,max_eq_right hs.1]

theorem mixture_continuous {r:ℝ}(hr:r∈Ico 0 1){f:Angle→ℂ}(fi:Integrable f circleHaar):
    Continuous (fun z:ℝ × Angle=>smoothed (r*clamp z.1) f z.2):=by
  have hc:Continuous clamp:=by unfold clamp;fun_prop
  apply (show ContinuousOn (integralAt f) (ball (0:ℂ) 1) from
    fun z hz=>(pole_analytic fi (mem_ball_zero_iff.mp hz)).continuousAt.continuousWithinAt).comp_continuous
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul (hc.comp continuous_fst))).mul ((fourier 1).continuous.comp continuous_snd)
  · intro z;apply mem_ball_zero_iff.mpr
    simp only [norm_mul,show ‖fourier 1 z.2‖=1 from Circle.norm_coe _,Complex.norm_real,mul_one]
    rw [Real.norm_of_nonneg hr.1,Real.norm_of_nonneg (clamp_range _).1]
    exact (mul_le_of_le_one_right hr.1 (clamp_range _).2).trans_lt hr.2

def mixture {r:ℝ}(hr:r∈Ico 0 1){f:Angle→ℂ}(fi:Integrable f circleHaar):C(ℝ,C(Angle,ℂ)):=
  (⟨_,mixture_continuous hr fi⟩:C(ℝ × Angle,ℂ)).curry

theorem weighted_continuous {y:ℂ}(hy:‖y‖<1):ContinuousOn (kernelRemainder y) (uIcc 0 1):=by
  have c(s:ℝ)(hs:s∈uIcc 0 1):1-y*(s:ℂ)≠0:=by rw [uIcc_of_le zero_le_one] at hs;exact safe_parameter hy hs
  have den:Continuous (fun s:ℝ=>1-y*(s:ℂ)):=continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  unfold kernelRemainder kernelSlope;apply Complex.continuous_ofReal.continuousOn.mul
  exact ((den.continuousOn.inv₀ c).pow 2).add ((continuous_const.mul Complex.continuous_ofReal).continuousOn.div (den.pow 3).continuousOn (fun s hs=>pow_ne_zero _ (c s hs)))

def seriesMixture {r:ℝ}(hr:r∈Ico 0 1){f:Angle→ℂ}(fi:Integrable f circleHaar)(y:ℂ):C(Angle,ℂ):=
  (1-y)⁻¹^2 • mixture hr fi 1 - ∫s in (0:ℝ)..1,kernelRemainder y s • mixture hr fi s

theorem series_value {r:ℝ}(hr:r∈Ico 0 1){f:Angle→ℂ}(fi:Integrable f circleHaar){y:ℂ}(hy:‖y‖<1)(u:Angle):
    seriesMixture hr fi y u=(1-y)⁻¹^2*smoothed r f u-
      ∫s in (0:ℝ)..1,kernelRemainder y s*smoothed (r*s) f u:=by
  let G:=mixture hr fi
  have c:ContinuousOn (fun s:ℝ=>kernelRemainder y s • G s) (uIcc 0 1):=(weighted_continuous hy).smul G.continuous.continuousOn
  have a: (∫s in (0:ℝ)..1,kernelRemainder y s • G s) u =
      ∫s in (0:ℝ)..1,kernelRemainder y s*(G s u):=
    by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      exact ContinuousMap.integral_apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp c.intervalIntegrable) u
  change (1-y)⁻¹^2*G 1 u-(∫s in (0:ℝ)..1,kernelRemainder y s • G s) u=_
  rw [a]
  have edge:G 1 u=smoothed r f u:=by change smoothed (r*clamp 1) f u=_;simp [clamp]
  rw [edge];apply congrArg (fun z:ℂ=>(1-y)⁻¹^2*smoothed r f u-z);apply intervalIntegral.integral_congr;intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  change kernelRemainder y s*smoothed (r*clamp s) f u=_
  rw [clamp_eq hs]

theorem series_bound {p r:ℝ}(hp:1<p)(hr:r∈Ico 0 1){y:ℂ}(hy:‖y‖<1)
    {f:Angle→ℂ}(hf:MemLp f (ENNReal.ofReal p) circleHaar):
    let pi:1≤ENNReal.ofReal p:=by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
    eLpNorm (seriesMixture hr (hf.integrable pi) y) (ENNReal.ofReal p) circleHaar≤
      ENNReal.ofReal ((32/‖1-y‖^2)*(32*exponentLoss p))*eLpNorm f (ENNReal.ofReal p) circleHaar:=by
  intro pi
  let P:=ENNReal.ofReal p
  letI:Fact (1≤P):=⟨pi⟩
  let Q:=ContinuousMap.toLp (E:=ℂ) P circleHaar ℂ
  let G:=mixture hr (hf.integrable pi)
  let b:=kernelRemainder y
  let M:=32*exponentLoss p*(eLpNorm f P circleHaar).toReal
  have loss:0<exponentLoss p:=loss_pos hp
  have Mn:0≤M:=by dsimp [M];positivity
  have n(G:C(Angle,ℂ)):‖Q G‖=(eLpNorm G P circleHaar).toReal:=by
    rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp circleHaar G)]
  have bd(s:ℝ):‖Q (G s)‖≤M:=by
    have h:=smoothed_all hp (r:=r*clamp s) ⟨mul_nonneg hr.1 (clamp_range s).1,(mul_le_of_le_one_right hr.1 (clamp_range s).2).trans_lt hr.2⟩ hf
    rw [n];apply (ENNReal.toReal_mono (by finiteness) h).trans_eq
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity :0≤32*exponentLoss p),M,P]
  have c:ContinuousOn (fun s:ℝ=>b s • G s) (uIcc 0 1):=(weighted_continuous hy).smul G.continuous.continuousOn
  have e:Q (seriesMixture hr (hf.integrable pi) y)=
      (1-y)⁻¹^2 • Q (G 1)-(∫s in (0:ℝ)..1,b s • Q (G s)):=by
    unfold seriesMixture;rw [map_sub,map_smul,←Q.intervalIntegral_comp_comm c.intervalIntegrable];simp [G]
  have ic:ContinuousOn (fun s:ℝ=>b s • Q (G s)) (uIcc 0 1):=(weighted_continuous hy).smul (Q.continuous.comp G.continuous).continuousOn
  have bint:‖∫s in (0:ℝ)..1,b s • Q (G s)‖≤(∫s in (0:ℝ)..1,‖b s‖)*M:=by
    rw [←intervalIntegral.integral_mul_const]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one ic.norm.intervalIntegrable ((weighted_continuous hy).norm.intervalIntegrable.mul_const M)
    intro s _;rw [norm_smul];gcongr;exact bd s
  let H:=seriesMixture hr (hf.integrable pi) y
  have hb:‖Q H‖≤(32/‖1-y‖^2)*M:=by
    rw [show H=seriesMixture hr (hf.integrable pi) y from rfl,e]
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    calc _ ≤ ‖(1-y)⁻¹^2‖*M+(∫s in (0:ℝ)..1,‖b s‖)*M:=add_le_add (mul_le_mul_of_nonneg_left (bd 1) (norm_nonneg _)) bint
         _ ≤ _:=by rw [←add_mul];exact mul_le_mul_of_nonneg_right (kernel_total_variation hy) Mn
  have result:=ENNReal.ofReal_le_ofReal hb
  rw [n,ENNReal.ofReal_toReal (H.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)).ne] at result
  have eq:(32/‖1-y‖^2)*M=((32/‖1-y‖^2)*(32*exponentLoss p))*(eLpNorm f (ENNReal.ofReal p) circleHaar).toReal:=by unfold M P;ring
  rw [eq,ENNReal.ofReal_mul (by positivity : 0≤(32/‖1-y‖^2)*(32*exponentLoss p)),ENNReal.ofReal_toReal hf.ne] at result
  exact result

end CauchyLp
