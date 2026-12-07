/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Laplacian
namespace HallRim

private theorem max_second {f : ℝ → ℝ} {x : ℝ} (mx : IsLocalMax f x) (c : ContinuousAt f x) :
    deriv (deriv f) x≤0 := by
  by_contra! high
  have mn := isLocalMin_of_deriv_deriv_pos high mx.deriv_eq_zero c
  have eq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [mx,mn] with y hi lo using le_antisymm hi lo
  have zero := eq.deriv.deriv_eq
  simp at zero
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem line_second {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ => f (x+t • v))) 0=iteratedFDeriv ℝ 2 f x ![v,v] := by
  let p := fun t : ℝ => x+t • v
  have pd (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id t).smul_const v).const_add x
  have p0 : p 0=x := by simp [p]
  have tends : Tendsto p (𝓝 0) (𝓝 x) := by simpa [p0] using (pd 0).continuousAt.tendsto
  obtain ⟨J,⟨U,hU,der⟩,smooth⟩ := contDiffAt_succ_iff_hasFDerivAt (n:=1) |>.mp hf
  have je : J =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [hU] with y hy using (der y hy).fderiv.symm
  have eq : deriv (fun r => f (p r)) =ᶠ[𝓝 0] fun r => J (p r) v := by
    filter_upwards [tends.eventually hU] with r hr
    exact ((der _ hr).comp_hasDerivAt r (pd r)).deriv
  have dj := (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have d0 := (show HasFDerivAt J (fderiv ℝ J x) (p 0) by simpa [p0] using dj).comp_hasDerivAt 0 (pd 0)
  have H := d0.clm_apply (hasDerivAt_const (0:ℝ) v)
  change deriv (deriv (fun r => f (p r))) 0=_
  have hval : deriv (fun r => (J (p r)) v) 0= ((fderiv ℝ J x) v) v := by
    simpa only [Function.comp_apply,map_zero,add_zero] using H.deriv
  rw [eq.deriv_eq,hval,iteratedFDeriv_two_apply,←je.fderiv_eq]
  simp

theorem laplacian_nonpos_at_max {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (mx : IsLocalMax f x) :
    Δ f x≤0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro j _
  let v := stdOrthonormalBasis ℝ E j
  rw [←line_second hf v]
  have pt : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    have C : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    simpa using (C.continuousAt (x:=(0:ℝ))).tendsto
  have m : IsLocalMax (fun t : ℝ => f (x+t • v)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ),f (x+t • v)≤f (x+(0:ℝ) • v)
    simp only [zero_smul,add_zero]
    exact pt.eventually mx
  apply max_second m
  change Tendsto _ _ (𝓝 (f (x+(0:ℝ) • v)))
  simp only [zero_smul,add_zero]
  exact hf.continuousAt.tendsto.comp pt

/-- A locally C² function with strictly negative Laplacian has the
harmonic comparison property on every relatively compact open test set. -/
theorem strict_comparison {D : Set E} {b : E → ℝ} (bc : Continuous b)
    (bs : ∀ x∈D,ContDiffAt ℝ 2 b x) (neg : ∀ x∈D,Δ b x<0)
    {U : Set E} (ou : IsOpen U) (compact : IsCompact (closure U)) (inside : closure U⊆D)
    {g : E → ℝ} (gc : ContinuousOn g (closure U)) (harm : HarmonicOnNhd g U)
    (boundary : ∀ x∈frontier U,g x≤b x) : ∀ x∈U,g x≤b x := by
  intro x hx
  by_contra! above
  obtain ⟨y,hy,mx⟩ := compact.exists_isMaxOn ⟨x,subset_closure hx⟩ (gc.sub bc.continuousOn)
  have far : 0<g y-b y := (sub_pos.mpr above).trans_le (mx (subset_closure hx))
  have yin : y∈U := by
    by_contra no
    have edge : y∈frontier U := by rw [frontier,ou.interior_eq];exact ⟨hy,no⟩
    linarith [boundary y edge]
  have H := harm y yin
  have mx' := mx.isLocalMax (Filter.mem_of_superset (ou.mem_nhds yin) subset_closure)
  have nonpos := laplacian_nonpos_at_max (H.1.sub (bs _ (inside hy))) mx'
  change Δ (g-b) y≤0 at nonpos
  rw [H.1.laplacian_sub (bs _ (inside hy)),H.2.self_of_nhds] at nonpos
  change 0-Δ b y≤0 at nonpos
  linarith [neg _ (inside hy)]

end HallRim
