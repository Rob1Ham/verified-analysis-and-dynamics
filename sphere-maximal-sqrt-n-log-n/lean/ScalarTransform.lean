/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import GaussianPrimitive
import KernelHeight

noncomputable section
open Set Real Filter Topology MeasureTheory
namespace SphericalLaplace

theorem pulled_integral {q L:ℝ} (hq:0<q) (hL:0<L) :
    ∫u in Ioi (0:ℝ),pulledDensity q L u=Real.sqrt Real.pi := by
  let bot:=-half-Real.exp (4*q*L)*half
  let top:=half-Real.exp (4*q*L)*half
  let F (u:ℝ):=if u=0 then bot else antiderivative q L u
  have hz:F 0=bot:=by simp [F]
  have hzero:ContinuousWithinAt F (Ici 0) 0:=by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
    rw [hz]
    exact (pull_limits hq hL).2.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu;simp [F,ne_of_gt (show 0<u from hu)])
  have htop:Tendsto F atTop (𝓝 top):=(pull_limits hq hL).1.congr'
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu;simp [F,hu.ne'])
  have d (u:ℝ) (hu:u∈Ioi (0:ℝ)): HasDerivAt F (pulledDensity q L u) u :=
    (pull_deriv q L hu).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds (show 0<u from hu)] with v hv;simp [F,hv.ne'])
  have pos (u:ℝ) (_:u∈Ioi (0:ℝ)):0≤pulledDensity q L u:=by unfold pulledDensity gauss;positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hzero d pos htop,hz]
  unfold top bot half
  ring

/-- Subordination integral (cf. Knopf 1987, eq. (8)), written without fractional powers on its domain μ>0. -/
def density (a l u:ℝ):=KernelHeight.height a l u/u

theorem scalar_transform {a l b:ℝ} (hl:0<l) (qb:0<a^2-b) :
    ∫u in Ioi (0:ℝ), density a l u*Real.exp (b*u)=Real.exp (-l*(Real.sqrt (a^2-b)-a)) := by
  let q:=Real.sqrt (a^2-b)
  let L:=l/2
  have qp:0<q:=Real.sqrt_pos.mpr qb
  have lp:0<L:=by unfold L;linarith
  have sq:q^2=a^2-b:=Real.sq_sqrt qb.le
  let H:=Real.exp (-l*(q-a))/Real.sqrt Real.pi
  let f (u:ℝ):=density a l u*Real.exp (b*u)
  have ch:=integral_comp_rpow_Ioi_of_pos (g:=f) (by norm_num : (0:ℝ)<2)
  change (∫u in Ioi (0:ℝ),f u)=Real.exp (-l*(q-a))
  rw [←ch]
  have transformed (u:ℝ) (hu:u∈Ioi (0:ℝ)): (2*u^((2:ℝ)-1)) • f (u^(2:ℝ))=H*pulledDensity q L u:=by
    have pu:0<u:=hu
    have e : Real.exp (a*l-a^2*u^2-l^2/(4*u^2))*Real.exp (b*u^2)=
        Real.exp (-l*(q-a))*Real.exp (-(q*u-(l/2)/u)^2):=by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      rw [show b=a^2-q^2 by linarith only [sq]]
      field_simp <;> ring
    simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,smul_eq_mul,
      f,density,KernelHeight.height,Real.sqrt_sq pu.le,H,pulledDensity,gauss,L]
    calc _=l/(Real.sqrt Real.pi*u^2)*(Real.exp (a*l-a^2*u^2-l^2/(4*u^2))*Real.exp (b*u^2)):=by field_simp <;> ring
         _=_:=by rw [e];field_simp <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi transformed,integral_const_mul,pulled_integral qp lp]
  unfold H;field_simp

theorem mass {a l:ℝ} (ha:0<a) (hl:0<l) : ∫u in Ioi (0:ℝ),density a l u=1 := by
  simpa [Real.sqrt_sq ha.le] using scalar_transform (a:=a) (b:=0) hl (by simpa using sq_pos_of_pos ha)

end SphericalLaplace
