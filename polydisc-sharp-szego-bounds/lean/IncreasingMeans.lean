import AnalyticDisc
noncomputable section
open Set Complex Real MeasureTheory Metric Filter Topology
open scoped ENNReal Interval NNReal
namespace DiskSobolev
open SurfacePower PolynomialMeans

def radialMean (G:ℂ→ℂ)(p r:ℝ):ℝ:=∫t,‖G ((r:ℂ)*circle t)‖^p ∂ang

theorem polynomial_radial_mono {ι:Type*}[DecidableEq ι](s:Finset ι)(c:ι→ℂ)(k:ι→ℕ)
    {p u v:ℝ}(hp:1<p)(up:0≤u)(uv:u≤v):
    radialMean (poly s c k) p u≤radialMean (poly s c k) p v:=by
  have vn:0≤v:=up.trans uv
  rcases eq_or_lt_of_le vn with eq|vp
  · have same:u=v:=by linarith
    rw [same]
  let coeff(j:ι):=c j*(v:ℂ)^(k j)
  have scaled(z:ℂ):poly s coeff k z=poly s c k ((v:ℂ)*z):=by
    unfold poly coeff;apply Finset.sum_congr rfl;intro j _;rw [mul_pow];ring
  let w:ℂ:=((u/v:ℝ):ℂ)
  have wu:‖w‖≤1:=by unfold w;rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg up vp.le)];exact (div_le_one vp).2 uv
  have e:=circle_contraction hp s coeff k wu
  simp_rw [scaled] at e
  have factor(t:ℝ):(v:ℂ)*(w*circle t)=(u:ℂ)*circle t:=by
    dsimp [w];push_cast;field_simp [show (v:ℂ)≠0 by exact_mod_cast vp.ne']
  simpa only [radialMean,factor] using e

theorem analytic_radial_mono {G:ℂ→ℂ}{R:ℝ≥0}(R1:1<R)(hg:DifferentiableOn ℂ G (closedBall (0:ℂ) R))
    {p u v:ℝ}(hp:1<p)(up:0≤u)(uv:u≤v)(vu:v≤1):
    radialMean G p u≤radialMean G p v:=by
  obtain ⟨c,sc,point⟩:=AnalyticDisc.approximation R1 hg
  have atR {r:ℝ}(rn:0≤r)(ru:r≤1):
      Tendsto (fun N=>radialMean (poly (Finset.range N) c id) p r) atTop (𝓝 (radialMean G p r)):=by
    apply AnalyticDisc.tests ang (fun t=>(r:ℂ)*circle t) (by unfold circle;fun_prop) _ G p (by linarith) c sc point
    exact Eventually.of_forall (fun t=>by rw [norm_mul,show ‖circle t‖=1 from Complex.norm_exp_ofReal_mul_I t,Complex.norm_real,Real.norm_of_nonneg rn,mul_one];exact ru)
  exact le_of_tendsto_of_tendsto' (atR up (uv.trans vu)) (atR (up.trans uv) vu)
    (fun N=>polynomial_radial_mono _ c id hp up uv)

end DiskSobolev
