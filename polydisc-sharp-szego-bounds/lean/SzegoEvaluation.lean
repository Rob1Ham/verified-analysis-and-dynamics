import SzegoSection

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace SzegoSection
open ProductCauchy HardyDensity PolydiscMoments PolydiscKernel

theorem closed_trace_space {n:ℕ} : (hardy n:Set (L2 n))=closure {f:L2 n | IsRadialTrace f} := by
  rw [closure_trace_eq]
  change closure ((Submodule.span ℂ (range (mode (n:=n)))) : Set (L2 n))=closure (polynomials n)
  suffices eq : ((Submodule.span ℂ (range (mode (n:=n)))) : Set (L2 n))=polynomials n by rw [eq]
  apply Set.Subset.antisymm _ polys_le
  intro f hf
  obtain ⟨c,ec⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨c.support,c,?_⟩
  rw [←ec]
  exact polynomial_lift c.support c

theorem polynomial_pairing {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1)
    (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    ⟪reprKernel hn hz,∑ j∈s,c j • mode j⟫_ℂ=∑ j∈s,c j*multi j z := by
  rw [evaluation]
  refine (integral_congr_ae ?_).trans (polynomial_integral hn hz s c id)
  filter_upwards [polynomial_lift s c] with v hv
  rw [hv]
  rfl

theorem larger_polydisc {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1)
    {G:V n→ℂ} {R:ℝ} (hR:1<R) (hd:DifferentiableOn ℂ G (box n R))
    (g:L2 n) (rep:(g:V n→ℂ)=ᵐ[surface n] G) : ⟪reprKernel hn hz,g⟫_ℂ=G z := by
  classical
  let K:=reprKernel hn hz
  let C:=((surface n) univ ^ (1/(2:ℝ≥0∞).toReal)).toReal
  have C0:0≤C:=ENNReal.toReal_nonneg
  by_contra h
  let e:=‖⟪K,g⟫_ℂ-G z‖
  have ep:0<e:=norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let A:=‖K‖*C+1
  have ap:0<A:=by dsimp [A];positivity
  let δ:=e/(2*A)
  have dp:0<δ:=by dsimp [δ];positivity
  obtain ⟨s,close⟩:=approximate hR hd δ dp
  let c:=coeff G R
  let p:L2 n:=∑ j∈s,c j • mode j
  have point:=close z (fun i=>(hz i).le)
  have bd:∀ᵐ v ∂surface n,‖g v-p v‖≤δ := by
    filter_upwards [rep,polynomial_lift s c,surface_support n] with v hv hp hbox
    change ‖g v-(∑ j∈s,c j • mode j) v‖≤δ
    rw [hv,hp]
    exact (close v hbox).le
  have normb:‖g-p‖≤δ*C:=difference_bound g p dp.le bd
  have approx:‖⟪K,g⟫_ℂ-⟪K,p⟫_ℂ‖≤‖K‖*(δ*C):=by
    rw [←inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left normb (norm_nonneg _))
  have value:⟪K,p⟫_ℂ=finiteSum G R s z := polynomial_pairing hn hz s c
  have triangle:=norm_add_le (⟪K,g⟫_ℂ-⟪K,p⟫_ℂ) (⟪K,p⟫_ℂ-G z)
  rw [sub_add_sub_cancel] at triangle
  rw [value,norm_sub_rev (finiteSum G R s z)] at triangle
  have q:e≤δ*A := by
    change e≤_ at triangle
    unfold A
    calc
      _ ≤ _ := triangle
      _ ≤ ‖K‖*(δ*C)+δ := add_le_add (by simpa only [value] using approx) point.le
      _ = δ*(‖K‖*C+1) := by ring
  have eq:δ*A=e/2 := by unfold δ;field_simp
  linarith only [q,eq,ep]

theorem radial_value {n:ℕ} (hn:0<n) {z:V n} (hz:∀i,‖z i‖<1)
    {F:V n→ℂ} (hd:DifferentiableOn ℂ F (unit n)) (g:ℝ→L2 n)
    (rep:∀ r∈Ioo 0 1,(g r:V n→ℂ)=ᵐ[surface n] radial F r) {f:L2 n}
    (lim:Tendsto g (𝓝[<] 1) (𝓝 f)) :
    (∫ v,kernel z v*f v ∂surface n)=F z := by
  have hzmem:z∈unit n:=hz
  have uopen:IsOpen (unit n):=by
    rw [show unit n=⋂ i:Fin n,{v:V n | ‖v i‖<1} by ext; simp [unit]]
    exact isOpen_iInter_of_finite (fun i=>isOpen_lt (continuous_apply i).norm continuous_const)
  have ct:ContinuousAt F z := (hd.continuousOn z hzmem).continuousAt (uopen.mem_nhds hzmem)
  have arg:Tendsto (fun r:ℝ=>(r:ℂ) • z) (𝓝[<] 1) (𝓝 z) := by
    have c:Continuous (fun r:ℝ=>(r:ℂ) • z) := by fun_prop
    simpa using (c.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto
  have equal:(fun r=>⟪reprKernel hn hz,g r⟫_ℂ)=ᶠ[𝓝[<] 1](fun r=>radial F r z) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    let R:=2/(1+r)
    have den:0<1+r:=by linarith [hr.1]
    have R1:1<R:=by unfold R;rw [lt_div_iff₀ den];linarith [hr.2]
    have prod:r*R<1:=by unfold R;rw [←mul_div_assoc,div_lt_iff₀ den];linarith [hr.2]
    apply larger_polydisc hn hz R1 _ _ (rep r hr)
    apply hd.comp (show DifferentiableOn ℂ (fun v:V n=>(r:ℂ) • v) (box n R) by fun_prop)
    intro v hv i
    change ‖(r:ℂ)*v i‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
    exact (mul_le_mul_of_nonneg_left (hv i) hr.1.le).trans_lt prod
  rw [←evaluation hn hz]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner lim) ((ct.tendsto.comp arg).congr' equal.symm)

end SzegoSection
