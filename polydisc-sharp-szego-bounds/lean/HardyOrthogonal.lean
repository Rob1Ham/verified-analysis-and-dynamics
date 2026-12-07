import HardyDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate
namespace HardyDensity
open ProductCauchy PolydiscMoments

/-- A radial boundary value in the full surface L² norm, as real radii approach one from below. -/
def IsRadialTrace {n:ℕ} (f:L2 n) : Prop :=
  ∃ (F:V n→ℂ) (g:ℝ→L2 n), DifferentiableOn ℂ F (unit n) ∧
    (∀ r∈Ioo 0 1,(g r:V n→ℂ)=ᵐ[surface n] radial F r) ∧
    Tendsto g (𝓝[<] 1) (𝓝 f)

theorem radius_sequence : Tendsto (fun k:ℕ=>(1:ℝ)-1/((k:ℝ)+2)) atTop (𝓝[<] 1) := by
  have h₁:Tendsto (fun k:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂:Tendsto (fun k:ℕ=>1/((k:ℝ)+2)) atTop (𝓝 0) := by
    have hh:=h₁.comp (tendsto_add_atTop_nat 1)
    norm_num [Function.comp_def, Nat.cast_add,add_assoc] at hh ⊢
    exact hh
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub h₂,Eventually.of_forall (fun k=>?_)⟩
  change 1-1/((k:ℝ)+2)<1
  have : 0<1/((k:ℝ)+2) := by positivity
  linarith

theorem trace_dense {n:ℕ} {f:L2 n} (hf:IsRadialTrace f) : f∈closure (polynomials n) := by
  rcases hf with ⟨F,g,hd,rep,lim⟩
  let r (k:ℕ):ℝ:=1-1/((k:ℝ)+2)
  have bounds (k:ℕ) : r k∈Ioo 0 1 := by
    have hp:0<((k:ℝ)+2) := by positivity
    dsimp [r]
    constructor
    · have := (div_lt_one hp).mpr (show 1<(k:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) k])
      linarith
    · linarith only [one_div_pos.mpr hp]
  exact hardy_total hd r (fun k=>⟨(bounds k).1.le,(bounds k).2⟩) (fun k=>g (r k))
    (fun k=>rep _ (bounds k)) (lim.comp radius_sequence)

theorem multi_diff {n:ℕ} (j:Fin n→ℕ) : Differentiable ℂ (multi j) := by
  unfold multi
  suffices all : ∀s:Finset (Fin n),Differentiable ℂ (fun z:V n=>∏ i∈s,z i^j i) from all Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact ((differentiable_apply i).pow (j i)).mul ih

def mode {n:ℕ} (j:Fin n→ℕ) : L2 n :=
  (MemLp.of_bound (f:=multi j) (multi_diff j).continuous.aestronglyMeasurable 1
    ((PolydiscKernel.surface_support n).mono fun _ hz=>PolydiscKernel.poly_bound hz j)).toLp _

theorem mode_ae {n:ℕ} (j:Fin n→ℕ) : (mode j:V n→ℂ)=ᵐ[surface n] multi j := MemLp.coeFn_toLp _

theorem radial_multi {n:ℕ} (j:Fin n→ℕ) (r:ℝ) (z:V n) :
    radial (multi j) r z=(r:ℂ)^(∑ i,j i)*multi j z := by
  simp [radial,multi,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem mode_isTrace {n:ℕ} (j:Fin n→ℕ) : IsRadialTrace (mode j) := by
  let d:=∑ i,j i
  refine ⟨multi j,fun r=>(r:ℂ)^d • mode j,(multi_diff j).differentiableOn,?_,?_⟩
  · intro r _
    filter_upwards [Lp.coeFn_smul ((r:ℂ)^d) (mode j),mode_ae j] with z hs hm
    rw [hs,Pi.smul_apply,smul_eq_mul,hm,radial_multi]
  · have h:Continuous (fun r:ℝ=>(r:ℂ)^d • mode j) := by fun_prop
    simpa using (h.continuousWithinAt (x:=(1:ℝ)) (s:=Iio 1)).tendsto

theorem modes_orthogonal {n:ℕ} {j k:Fin n→ℕ} (ne:j≠k) : ⟪mode j,mode k⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (PolydiscMoments.orthogonal (Ne.symm ne))
  filter_upwards [mode_ae j,mode_ae k] with z hj hk
  rw [hj,hk]
  rfl

theorem polynomial_lift {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    ((∑ j∈s,c j • mode j : L2 n):V n→ℂ)=ᵐ[surface n] (fun z=>∑ j∈s,c j*multi j z) := by
  have hs:=Lp.coeFn_fun_finsetSum s (fun j=>c j • mode j)
  have A : ∀ᵐ z ∂surface n,∀ j∈s,(c j • mode j) z=c j*multi j z := by
    rw [Finset.eventually_all];intro j _
    filter_upwards [Lp.coeFn_smul (c j) (mode j),mode_ae j] with z h e
    rw [h,Pi.smul_apply,smul_eq_mul,e]
  filter_upwards [hs,A] with z h all
  rw [h]
  exact Finset.sum_congr rfl all

theorem polynomial_isTrace {n:ℕ} {g:L2 n} (hg:g∈polynomials n) : IsRadialTrace g := by
  obtain ⟨s,c,eq⟩:=hg
  let d (j:Fin n→ℕ):=∑ i,j i
  have eg:g=∑ j∈s,c j • mode j := Lp.ext (eq.trans (polynomial_lift s c).symm)
  let P (z:V n):=∑ j∈s,c j*multi j z
  let G (r:ℝ):=∑ j∈s,(c j*(r:ℂ)^(d j)) • mode j
  have polyDiff (t:Finset (Fin n→ℕ)) : Differentiable ℂ (fun z:V n=>∑ j∈t,c j*multi j z) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((multi_diff i).const_mul (c i)).add ih
  refine ⟨P,G,(polyDiff s).differentiableOn,?_,?_⟩
  · intro r _
    filter_upwards [polynomial_lift s (fun j=>c j*(r:ℂ)^(d j))] with z hs
    change (∑ j∈s,(c j*(r:ℂ)^(d j)) • mode j) z=_
    rw [hs]
    unfold radial P
    refine Finset.sum_congr rfl (fun j _=>?_)
    change c j*(r:ℂ)^(d j)*multi j z=c j*radial (multi j) r z
    rw [radial_multi,mul_assoc]
  · have ct:Continuous G := by unfold G;fun_prop
    have val:G 1=g := by unfold G;rw [eg];simp
    rw [←val]
    exact ct.continuousAt.continuousWithinAt.tendsto

theorem closure_trace_eq {n:ℕ} : closure {f:L2 n | IsRadialTrace f}=closure (polynomials n) :=
  le_antisymm (closure_minimal (fun _ hf=>trace_dense hf) isClosed_closure)
    (closure_mono (fun _ hg=>polynomial_isTrace hg))

theorem orthogonal_trace_zero {n:ℕ} {f:L2 n} (hf:IsRadialTrace f)
    (zero:∀j:Fin n→ℕ,⟪mode j,f⟫_ℂ=0) : f=0 := by
  let Z:Set (L2 n):={u | ⟪u,f⟫_ℂ=0}
  have closed:IsClosed Z := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have inc:polynomials n⊆Z := by
    rintro g ⟨s,c,eq⟩
    have e:g=∑ j∈s,c j • mode j := Lp.ext (eq.trans (polynomial_lift s c).symm)
    change ⟪g,f⟫_ℂ=0
    rw [e,sum_inner];simp [inner_smul_left,zero]
  exact inner_self_eq_zero.mp (show ⟪f,f⟫_ℂ=0 from (closure_minimal inc closed) (trace_dense hf))

end HardyDensity
