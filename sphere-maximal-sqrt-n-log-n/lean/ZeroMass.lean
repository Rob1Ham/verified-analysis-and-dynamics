/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import ScalarTransform
open Set Filter Topology Real MeasureTheory
noncomputable section
namespace SphericalLaplace

theorem zero_pull_limits {L:ℝ} (lp:0<L):
  Tendsto (antiderivative 0 L) atTop (𝓝 (half-exp (4*0*L)*half)) ∧
  Tendsto (antiderivative 0 L) (𝓝[>] 0) (𝓝 (-half-exp (4*0*L)*half)) := by
  have decay:Tendsto (fun u:ℝ=>L/u) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul L
  have blow:Tendsto (fun u:ℝ=>L/u) (𝓝[>] 0) atTop:=by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop lp
  have neg:=tendsto_neg_atTop_atBot.comp blow
  have prim:ContinuousAt primitive 0:=(derivative 0).continuousAt
  have ident: antiderivative 0 L=(fun x=>primitive (-(L/x))-primitive (L/x)):=by funext x;simp [antiderivative]
  rw [ident]
  constructor
  · simpa [antiderivative] using (prim.tendsto.comp (by simpa using decay.neg)).sub (prim.tendsto.comp decay)
  · simpa [antiderivative] using (limits.2.comp neg).sub (limits.1.comp blow)
theorem pulled_integral_zero {L:ℝ} (hL:0<L) :
    ∫u in Ioi (0:ℝ),pulledDensity 0 L u=Real.sqrt Real.pi := by
  let bot:=-half-Real.exp (4*0*L)*half
  let top:=half-Real.exp (4*0*L)*half
  let F (u:ℝ):=if u=0 then bot else antiderivative 0 L u
  have hz:F 0=bot:=by simp [F]
  have hzero:ContinuousWithinAt F (Ici 0) 0:=by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto F (𝓝[>] 0) (𝓝 (F 0))
    rw [hz]
    exact (zero_pull_limits hL).2.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu;simp [F,ne_of_gt (show 0<u from hu)])
  have htop:Tendsto F atTop (𝓝 top):=(zero_pull_limits hL).1.congr'
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu;simp [F,hu.ne'])
  have d (u:ℝ) (hu:u∈Ioi (0:ℝ)): HasDerivAt F (pulledDensity 0 L u) u :=
    (pull_deriv 0 L hu).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds (show 0<u from hu)] with v hv;simp [F,hv.ne'])
  have pos (u:ℝ) (_:u∈Ioi (0:ℝ)):0≤pulledDensity 0 L u:=by unfold pulledDensity gauss;positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hzero d pos htop,hz]
  unfold top bot half
  ring

theorem scalar_transform_endpoint {a l b:ℝ} (hl:0<l) (qb:a^2-b=0) :
    ∫u in Ioi (0:ℝ), density a l u*Real.exp (b*u)=Real.exp (-l*(Real.sqrt (a^2-b)-a)) := by
  let q:=Real.sqrt (a^2-b)
  let L:=l/2
  have qp:q=0:=by simp [q,qb]
  have lp:0<L:=by unfold L;linarith
  have sq:q^2=a^2-b:=Real.sq_sqrt (le_of_eq qb.symm)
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
  rw [setIntegral_congr_fun measurableSet_Ioi transformed,integral_const_mul,qp,pulled_integral_zero lp]
  unfold H;rw [qp];field_simp

theorem closed_scalar_transform {a l b:ℝ} (hl:0<l) (h:0≤a^2-b) :
    ∫u in Ioi (0:ℝ),density a l u*Real.exp (b*u) = Real.exp (-l*(Real.sqrt (a^2-b)-a)) := by
  rcases h.eq_or_lt with z|p
  · exact scalar_transform_endpoint hl z.symm
  · exact scalar_transform hl p

theorem degree_transform {n:ℕ} (hn:2≤n) (k:ℕ) {l:ℝ} (lp:0<l):
    ∫u in Ioi (0:ℝ),density (((n:ℝ)-2)/2) l u*Real.exp (-((k:ℝ)*(k+n-2))*u)
      =Real.exp (-l*(k:ℝ)):=by
  let a:=((n:ℝ)-2)/2
  have n2:(2:ℝ)≤n:=by exact_mod_cast hn
  have nn:0≤(k:ℝ)+a:=by dsimp [a];linarith [Nat.cast_nonneg (α:=ℝ) k]
  have sq:a^2-(-((k:ℝ)*(k+n-2)))=((k:ℝ)+a)^2:=by dsimp [a];ring
  have h:=closed_scalar_transform (a:=a) (b:=-((k:ℝ)*(k+n-2))) lp (sq ▸ sq_nonneg _)
  rw [sq,Real.sqrt_sq nn,add_sub_cancel_right] at h
  exact h

theorem all_mass {a l:ℝ} (ha:0≤a) (hl:0<l):∫u in Ioi (0:ℝ),density a l u=1 := by
  rcases ha.eq_or_lt with z|p
  · subst a
    simpa using scalar_transform_endpoint (a:=0) (b:=0) hl (by norm_num)
  · exact mass p hl

end SphericalLaplace
