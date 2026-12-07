import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal
namespace HallBrownian

private theorem gaussian_fourth (v : ℝ≥0) :
    ∫ x : ℝ, x^4 ∂gaussianReal 0 v = 3*(v:ℝ)^2 := by
  let f := fun x : ℝ => Real.exp ((v:ℝ)*x^2/2)
  have df (x : ℝ) : HasDerivAt f (v*x*f x) x := by
    dsimp [f]; convert (((hasDerivAt_id x).pow 2).const_mul (v:ℝ) |>.div_const 2).exp using 1 <;> simp [Pi.mul_def,Pi.pow_def] <;> ring
  have d1 : deriv f = fun x : ℝ => v*x*f x := funext fun x => (df x).deriv
  let g := fun x : ℝ => (v+v^2*x^2)*f x
  have d2 (x : ℝ) : HasDerivAt (fun t : ℝ => v*t*f t) (g x) x := by
    dsimp only [g]; convert (((hasDerivAt_id x).const_mul (v:ℝ)).mul (df x)) using 1 <;> simp [Pi.mul_def,Pi.pow_def] <;> ring
  let j := fun x : ℝ => (3*v^2*x+v^3*x^3)*f x
  have d3 (x : ℝ) : HasDerivAt g (j x) x := by
    dsimp [g,j];convert (((((hasDerivAt_id x).pow 2).const_mul ((v:ℝ)^2)).const_add (v:ℝ)).mul (df x)) using 1 <;> simp [Pi.mul_def,Pi.pow_def] <;> ring
  have d4 : HasDerivAt j (3*(v:ℝ)^2) 0 := by
    have a := (hasDerivAt_id (0:ℝ)).const_mul (3*(v:ℝ)^2)
    have b := ((hasDerivAt_id (0:ℝ)).pow 3).const_mul ((v:ℝ)^3)
    convert (a.add b).mul (df 0) using 1 <;> simp [j,f,Pi.mul_def,Pi.pow_def,Pi.add_def]
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 v)) 0 := by
      rw [iteratedDeriv_mgf_zero] <;> simp
    _ = 3*(v:ℝ)^2 := by
      rw [mgf_fun_id_gaussianReal];simp only [zero_mul,zero_add]
      change iteratedDeriv 4 f 0=_
      rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,d1,
        show deriv (fun t : ℝ => v*t*f t)=g from funext fun x => (d2 x).deriv,
        show deriv g=j from funext fun x => (d3 x).deriv]
      exact d4.deriv

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem brownian_second {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, (W t ω)^2 ∂P = (t:ℝ) := by
  have hv := h.toIsPreBrownianReal.covariance_eval t t
  rw [covariance_self (h.toIsPreBrownianReal.aemeasurable t)] at hv
  rw [variance_of_integral_eq_zero (h.toIsPreBrownianReal.aemeasurable t) (h.toIsPreBrownianReal.integral_eval t)] at hv
  simpa using hv

theorem brownian_fourth {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) (t : ℝ≥0) :
    ∫ ω, (W t ω)^4 ∂P = 3*(t:ℝ)^2 := by
  have hl := h.toIsPreBrownianReal.hasLaw_eval t
  change ∫ ω, ((fun x : ℝ => x^4) ∘ (W t)) ω ∂P = _
  rw [hl.integral_comp (by fun_prop)]
  exact gaussian_fourth t

theorem brownian_magnitude {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) (t : ℝ≥0)
    {K : ℝ} (hK : 0<K) :
    P {ω | K≤|W t ω|} ≤ ENNReal.ofReal ((t:ℝ)/K^2) := by
  have h2 := (h.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hv := h.toIsPreBrownianReal.covariance_eval t t
  rw [covariance_self h2.aemeasurable,min_self] at hv
  have hc := meas_ge_le_variance_div_sq h2 hK
  simpa [h.toIsPreBrownianReal.integral_eval t,hv] using hc


private theorem square_memLp {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (t : ℝ≥0) :
    MemLp (fun ω => B t ω ^ 2) 2 P := by
  have h4 : MemLp (B t) 4 P := (h.toIsPreBrownianReal.hasLaw_eval t).memLp (memLp_id_gaussianReal 4)
  haveI : ENNReal.HolderTriple 4 4 2 := by
    rw [ENNReal.holderTriple_iff]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  simpa only [pow_two, Pi.mul_def] using h4.mul h4

theorem square_variance {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (t : ℝ≥0) :
    Var[fun ω => B t ω ^ 2;P] = 2*(t:ℝ)^2 := by
  rw [variance_eq_sub (square_memLp h t)]
  have hf := brownian_fourth h t
  have hs := brownian_second h t
  change (∫ ω, (B t ω ^ 2)^2 ∂P) - (∫ ω, B t ω^2 ∂P)^2 = _
  simp_rw [←pow_mul]
  rw [show 2*2=4 by decide,hf,hs]
  ring

/-- The variance of |Y(t)|² when Y is the coordinate vector divided
by √d. Independence is imposed on the Brownian processes themselves. -/
theorem radial_variance {d : ℕ} (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : Pairwise (fun i j => IndepFun (fun ω t => B i t ω) (fun ω t => B j t ω) P))
    (t : ℝ≥0) :
    Var[fun ω => (d:ℝ)⁻¹* ∑ i, (B i t ω)^2;P] = 2*(t:ℝ)^2/d := by
  let Z := fun (i : Fin d) ω => (B i t ω)^2
  have hsq (i : Fin d) : MemLp (Z i) 2 P := square_memLp (hB i) t
  have indep {i j : Fin d} (h : i≠j) : IndepFun (Z i) (Z j) P :=
    (hind h).comp (show Measurable (fun p : ℝ≥0 → ℝ => p t ^ 2) by fun_prop)
      (show Measurable (fun p : ℝ≥0 → ℝ => p t ^ 2) by fun_prop)
  have var := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hsq i) (fun _ _ _ _ h => indep h)
  have id : (fun ω => (d:ℝ)⁻¹* ∑ i, (B i t ω)^2) =
      fun ω => (d:ℝ)⁻¹*(∑ i, Z i) ω := by ext; simp [Z]
  rw [id,variance_const_mul,var]
  simp only [Z,square_variance (hB _) t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne'] <;> ring

/-- The normalized squared radius minus the deterministic time parameter. -/
def radialError {d : ℕ} (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (d:ℝ)⁻¹*(∑ i,(B i t ω)^2)-(t:ℝ)

theorem radialError_memLp {d : ℕ} (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (t : ℝ≥0) :
    MemLp (radialError B t) 2 P :=
  ((memLp_finsetSum _ (fun i _ => square_memLp (hB i) t)).const_mul _).sub (memLp_const _)

theorem radialError_second {d : ℕ} (hd : 0<d) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) (t : ℝ≥0) :
    ∫ ω,(radialError B t ω)^2 ∂P = 2*(t:ℝ)^2/d := by
  let Q := fun ω => (d:ℝ)⁻¹*(∑ i,(B i t ω)^2)
  have hq : MemLp Q 2 P := (memLp_finsetSum _ (fun i _ => square_memLp (hB i) t)).const_mul _
  have m : ∫ ω,Q ω ∂P=t := by
    dsimp only [Q]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (square_memLp (hB i) t).integrable (by norm_num))]
    simp only [brownian_second (hB _) t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne']
  have v := radial_variance hd B hB (fun i j h => hI.indepFun h) t
  change Var[Q;P]=_ at v
  rw [variance_eq_integral hq.aemeasurable,m] at v
  exact v

end HallBrownian
