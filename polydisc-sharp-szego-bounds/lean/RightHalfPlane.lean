import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
open Real Complex
namespace CauchyLp

theorem angular_power {p θ:ℝ}(hp:1<p)(pu:p≤2)(tn:0≤θ)(tu:θ≤Real.pi/2):
    1+(2/(p-1))*Real.cos (p*θ)≤((8/(p-1))*Real.cos θ)^p:=by
  let δ:=p-1
  let t:=Real.pi/2-Real.pi*δ/8
  have dp:0<δ:=sub_pos.mpr hp
  have du:δ≤1:=by dsimp [δ];linarith
  have tpos:0≤t:=by dsimp [t];nlinarith [mul_le_mul_of_nonneg_left du Real.pi_pos.le]
  have tmax:t≤Real.pi/2:=by dsimp [t];linarith [mul_nonneg Real.pi_pos.le dp.le]
  have maxθ:p*θ≤Real.pi:=by nlinarith [mul_le_mul pu tu tn (by norm_num : 0≤(2:ℝ))]
  have cospos:0≤Real.cos θ:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],tu⟩
  change 1+2/δ*Real.cos (p*θ)≤(8/δ*Real.cos θ)^p
  by_cases small:θ≤t
  · have s:=Real.le_sin_mul (show 0≤δ/4 by positivity) (show δ/4≤1 by linarith)
    have cs:t=Real.pi/2-(Real.pi/2)*(δ/4):=by dsimp only [t];ring
    rw [←Real.cos_pi_div_two_sub,←cs] at s
    have ct:δ/4≤Real.cos θ:=s.trans (Real.cos_le_cos_of_nonneg_of_le_pi tn (by linarith [Real.pi_pos] :t≤Real.pi) small)
    have same:Real.cos (p*θ)≤Real.cos θ:=Real.cos_le_cos_of_nonneg_of_le_pi tn maxθ (by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) tn])
    have t1:1≤4/δ*Real.cos θ:=by field_simp [dp];linarith
    have third:1+2/δ*Real.cos (p*θ)≤8/δ*Real.cos θ:=by
      calc _ ≤ 1+2/δ*Real.cos θ:=by gcongr
           _ ≤ _:=by field_simp [dp];linarith
    exact third.trans (Real.self_le_rpow_of_one_le (by field_simp [dp];linarith) hp.le)
  · have sinlo:=Real.le_sin_mul (show 0≤δ/2 by positivity) (show δ/2≤1 by linarith)
    have center:Real.pi/2+Real.pi/2*(δ/2)≤p*t:=by
      have e:p=1+δ:=by dsimp [δ];ring
      dsimp [t]
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le dp.le) (sub_nonneg.mpr pu),
        congrArg (fun x:ℝ=>Real.pi/2*x) e]
    have cmp:=Real.cos_le_cos_of_nonneg_of_le_pi (by positivity :0≤Real.pi/2+Real.pi/2*(δ/2))
      maxθ (center.trans (mul_le_mul_of_nonneg_left (le_of_not_ge small) (by linarith)))
    simp only [Real.cos_add,Real.cos_pi_div_two,zero_mul,Real.sin_pi_div_two,one_mul,zero_sub] at cmp
    have neg:1+2/δ*Real.cos (p*θ)≤0:=by
      field_simp [dp];linarith
    exact neg.trans (Real.rpow_nonneg (mul_nonneg (by positivity) cospos) _)

theorem positive_power {p:ℝ}(hp:1<p)(pu:p≤2){z:ℂ}(zr:0≤z.re):
    ‖z‖^p+2/(p-1)*(z^(p:ℂ)).re≤(8/(p-1)*z.re)^p:=by
  let θ:=|z.arg|
  have a:=angular_power hp pu (abs_nonneg z.arg) (Complex.abs_arg_le_pi_div_two_iff.mpr zr)
  have argp:Real.cos (p*|z.arg|)=Real.cos (z.arg*p):=by
    calc Real.cos (p*|z.arg|) = Real.cos (|p*z.arg|):=by rw [abs_mul,abs_of_nonneg (show 0≤p by linarith)]
         _ = _:=by rw [Real.cos_abs,mul_comm]
  rw [Real.cos_abs,argp] at a
  rw [Complex.cpow_ofReal_re]
  have cn:0≤Real.cos (z.arg):=by rw [←Real.cos_abs];exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z.arg,Real.pi_pos],Complex.abs_arg_le_pi_div_two_iff.mpr zr⟩
  have mulb:=mul_le_mul_of_nonneg_left a (Real.rpow_nonneg (norm_nonneg z) p)
  rw [←Real.mul_rpow (norm_nonneg _) (mul_nonneg (by positivity) cn)] at mulb
  convert mulb using 1
  · ring
  · congr 1;rw [←Complex.norm_mul_cos_arg z];ring

end CauchyLp
