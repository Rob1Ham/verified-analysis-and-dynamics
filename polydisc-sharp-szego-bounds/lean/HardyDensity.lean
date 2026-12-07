import CauchyApprox
import KernelBounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped ENNReal
namespace HardyDensity
open ProductCauchy PolydiscMoments

abbrev L2 (n:ℕ) := Lp ℂ 2 (surface n)

def polynomials (n:ℕ) : Set (L2 n) := {g | ∃ (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ),
    (g:V n→ℂ)=ᵐ[surface n] (fun z=>∑ j∈s,c j*multi j z)}

theorem finite_mem {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    MemLp (fun z:V n=>∑ j∈s,c j*multi j z) 2 (surface n) := by
  let P (z:V n):=∑ j∈s,c j*multi j z
  have ct:Continuous P := by unfold P multi;fun_prop
  have compact : IsCompact (box n 1) := by rw [box_closed zero_le_one];exact isCompact_closedBall _ _
  obtain ⟨B,b⟩:=compact.exists_bound_of_continuousOn ct.continuousOn
  exact MemLp.of_bound ct.aestronglyMeasurable B ((PolydiscKernel.surface_support n).mono fun z hz=>b z hz)

theorem difference_bound {n:ℕ} (f g:L2 n) {δ:ℝ} (dp:0≤δ) (close:∀ᵐ z ∂surface n,‖f z-g z‖≤δ) :
    ‖f-g‖ ≤ δ*((surface n) univ ^ (1/(2:ℝ≥0∞).toReal)).toReal := by
  have h : ∀ᵐ z ∂surface n, ‖(f-g) z‖≤‖(δ:ℂ)‖ := by
    filter_upwards [Lp.coeFn_sub f g,close] with z eq bound
    rw [eq]
    simpa [Complex.norm_real,Real.norm_of_nonneg dp] using bound
  have cn : MemLp (fun _:V n=>(δ:ℂ)) 2 (surface n) := memLp_const _
  have e := ENNReal.toReal_mono cn.eLpNorm_lt_top.ne (eLpNorm_mono_ae (Lp.aestronglyMeasurable (f-g)) h)
  rw [Lp.norm_def]
  apply e.trans_eq
  rw [eLpNorm_const' _ (by norm_num) (by norm_num),ENNReal.toReal_mul]
  simp [Complex.norm_real,Real.norm_of_nonneg dp]

theorem inside_closure {n:ℕ} {G:V n→ℂ} {R:ℝ} (hR:1<R) (hd:DifferentiableOn ℂ G (box n R))
    (g:L2 n) (rep:(g:V n→ℂ)=ᵐ[surface n] G) : g∈closure (polynomials n) := by
  classical
  let C:=((surface n) univ ^ (1/(2:ℝ≥0∞).toReal)).toReal
  have C0:0≤C := ENNReal.toReal_nonneg
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  let δ:=ε/(1+C)
  have dp : 0<δ := by dsimp [δ];positivity
  obtain ⟨s,p⟩:=approximate hR hd δ dp
  let P:=finiteSum G R s
  have mem:MemLp P 2 (surface n) := finite_mem s (coeff G R)
  let w:L2 n:=mem.toLp P
  refine ⟨w,⟨s,coeff G R,mem.coeFn_toLp⟩,?_⟩
  have close:∀ᵐ z ∂surface n,‖g z-w z‖≤δ := by
    filter_upwards [rep,mem.coeFn_toLp,PolydiscKernel.surface_support n] with z hg hw hz
    change ‖g z-(mem.toLp P) z‖≤δ
    rw [hg,hw]
    exact (p z hz).le
  rw [dist_eq_norm]
  apply (difference_bound g w dp.le close).trans_lt
  change δ*C<ε
  have eq : δ*(1+C)=ε := by unfold δ;field_simp
  nlinarith

def radial {n:ℕ} (F:V n→ℂ) (r:ℝ) (z:V n):=F ((r:ℂ) • z)
def unit (n:ℕ) : Set (V n):= {z | ∀ i,‖z i‖<1}

/-- Every L² radial boundary trace of a holomorphic function is in the L² closure of the holomorphic polynomials. -/
theorem hardy_total {n:ℕ} {F:V n→ℂ} (hd:DifferentiableOn ℂ F (unit n)) (r:ℕ→ℝ)
    (bounds:∀k,0≤r k ∧ r k<1) (g:ℕ→L2 n) (rep:∀k,(g k:V n→ℂ)=ᵐ[surface n] radial F (r k))
    {f:L2 n} (lim:Tendsto g atTop (𝓝 f)) : f∈closure (polynomials n) := by
  apply isClosed_closure.mem_of_tendsto lim
  apply Eventually.of_forall
  intro k
  let a:=r k
  have hp:0≤a:=(bounds k).1
  have hl:a<1:=(bounds k).2
  let R:=2/(1+a)
  have den:0<1+a:=by positivity
  have R1:1<R := by unfold R;rw [lt_div_iff₀ den];linarith
  have product:a*R<1 := by unfold R;rw [←mul_div_assoc,div_lt_iff₀ den];linarith
  apply inside_closure R1 _ _ (rep k)
  apply hd.comp (show DifferentiableOn ℂ (fun z:V n=>(a:ℂ) • z) (box n R) by fun_prop)
  intro z hz i
  change ‖(a:ℂ)*z i‖<1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (hz i) hp).trans_lt product

end HardyDensity
