import ProductCauchy
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
namespace ProductCauchy

def multi {n:ℕ} (j:Fin n→ℕ) (z:V n) : ℂ := ∏ i,z i^(j i)
def reciprocal {n:ℕ} (j:Fin n→ℕ) (w:V n) : ℂ := ∏ i,(w i)⁻¹^(j i+1)
def summand {n:ℕ} (j:Fin n→ℕ) (zw:V n × V n) : ℂ := multi j zw.1*reciprocal j zw.2
def upper {n:ℕ} (R:ℝ) (j:Fin n→ℕ) : ℝ := ∏ i,R⁻¹^(j i+1)

theorem product_series {n:ℕ} (f:Fin n→ℕ→ℂ) (v:V n) (h:∀ i,HasSum (f i) (v i)) :
    HasSum (fun j:Fin n→ℕ=>∏ i,f i (j i)) (∏ i,v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ (f:=v)]
    apply (Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).hasSum_iff.mp
    have rest:=ih (fun i=>f i.succ) (fun i=>v i.succ) (fun i=>h i.succ)
    have first:=h 0
    have p : HasSum (fun q:ℕ × (Fin n→ℕ)=>f 0 q.1*∏ i:Fin n, f i.succ (q.2 i)) (v 0*∏ i:Fin n,v i.succ) := by
      rw [←first.tsum_eq,←rest.tsum_eq,tsum_mul_tsum_of_summable_norm first.summable.norm rest.summable.norm]
      exact (summable_mul_of_summable_norm first.summable.norm rest.summable.norm).hasSum
    simpa [Function.comp_def,Fin.prod_univ_succ] using p

theorem geometric {z w:ℂ} (hw:w≠0) (lt:‖z‖<‖w‖) :
    HasSum (fun k:ℕ=>z^k*w⁻¹^(k+1)) (w-z)⁻¹ := by
  have small : ‖z*w⁻¹‖<1 := by rw [←div_eq_mul_inv,norm_div];exact (div_lt_one (norm_pos_iff.mpr hw)).mpr lt
  have h := (hasSum_geometric_of_norm_lt_one small).mul_right w⁻¹
  have nz : w-z≠0 := sub_ne_zero.mpr (fun h=>lt.ne (congrArg norm h.symm))
  have eq : (1-z*w⁻¹)⁻¹*w⁻¹=(w-z)⁻¹ := by
    rw [show 1-z*w⁻¹=(w-z)/w by field_simp]
    field_simp
  rw [←eq]
  convert h using 1
  funext k
  rw [mul_pow,pow_succ]
  ring

theorem series {n:ℕ} {z w:V n} (hw:∀ i,w i≠0) (lt:∀ i,‖z i‖<‖w i‖) :
    HasSum (fun j=>summand j (z,w)) (K z w) := by
  simpa [summand,multi,reciprocal,K,Finset.prod_mul_distrib] using
    product_series (fun i k=>(z i)^k*(w i)⁻¹^(k+1)) (fun i=>(w i-z i)⁻¹) (fun i=>geometric (hw i) (lt i))

theorem summable_upper {n:ℕ} {R:ℝ} (hR:1<R) : Summable (upper (n:=n) R) := by
  let z : V n := fun _=>1
  let w : V n := fun _=>(R:ℂ)
  have Rpos : 0<R := zero_lt_one.trans hR
  have h := (series (z:=z) (w:=w) (fun _=>Complex.ofReal_ne_zero.mpr Rpos.ne') (fun i=>by simpa [z,w,Complex.norm_real,Real.norm_of_nonneg Rpos.le] using hR)).summable.norm
  convert h using 1
  funext j
  simp [upper,summand,multi,reciprocal,z,w,norm_prod,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg Rpos.le]

theorem bound {n:ℕ} {R:ℝ} (z w:V n) (hz:∀ i,‖z i‖≤1) (hw:∀ i,‖w i‖=R) (j:Fin n→ℕ) :
    ‖summand j (z,w)‖≤upper R j := by
  unfold summand multi reciprocal upper
  simp only [norm_mul,norm_prod,norm_pow,norm_inv,hw]
  apply mul_le_of_le_one_left (Finset.prod_nonneg (fun i _=>by have t:0≤R:=(hw i) ▸ norm_nonneg (w i);positivity))
  exact Finset.prod_le_one₀ (fun i _=>pow_nonneg (norm_nonneg _) _) (fun i _=>pow_le_one₀ (norm_nonneg _) (hz i))

theorem uniform {n:ℕ} {R:ℝ} (hR:1<R) :
    TendstoUniformlyOn (fun s : Finset (Fin n→ℕ)=>fun zw:V n × V n=>∑ j∈s,summand j zw)
      (fun zw=>K zw.1 zw.2) atTop {zw | (∀i,‖zw.1 i‖≤1) ∧ (∀i,‖zw.2 i‖=R)} := by
  have h := tendstoUniformlyOn_tsum (summable_upper (n:=n) hR)
    (s:={zw : V n × V n | (∀i,‖zw.1 i‖≤1) ∧ (∀i,‖zw.2 i‖=R)})
    (fun j zw hit=>bound zw.1 zw.2 hit.1 hit.2 j)
  apply h.congr_right
  intro zw hit
  apply (series _ _).tsum_eq
  · intro i
    exact norm_pos_iff.mp ((hit.2 i).symm ▸ zero_lt_one.trans hR)
  · intro i;rw [hit.2 i];exact (hit.1 i).trans_lt hR

end ProductCauchy
