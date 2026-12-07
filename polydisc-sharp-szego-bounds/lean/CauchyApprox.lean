import CauchyExpansion

noncomputable section
open Set Complex MeasureTheory Metric Filter Topology
namespace ProductCauchy
set_option maxHeartbeats 650000

theorem box_closed {n:ℕ} {R:ℝ} (hp:0≤R) : box n R=closedBall 0 R := by
  ext v
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hp]
  rfl

theorem integrable_reciprocal {n:ℕ} {R:ℝ} (hR:0<R) {F:V n→ℂ} (c:ContinuousOn F (box n R)) (j:Fin n→ℕ) :
    TorusIntegrable (fun w=>reciprocal j w*F w) 0 (fun _=>R) := by
  let T:=torusMap (0:V n) (fun _=>R)
  have co:Continuous T := by unfold T torusMap;fun_prop
  have cf : ContinuousOn (fun θ=>F (T θ)) (Icc (0:Fin n→ℝ) (fun _=>2*Real.pi)) :=
    c.comp co.continuousOn (fun θ _ i=>(on_torus hR.le θ i).le)
  have each (i:Fin n) : Continuous (fun θ=>(T θ i)⁻¹^(j i+1)) := by
    apply Continuous.pow
    apply (show Continuous (fun θ=>T θ i) by fun_prop).inv₀
    intro θ;exact norm_pos_iff.mp ((on_torus hR.le θ i).symm ▸ hR)
  exact ((continuous_finsetProd _ (fun i _=>each i)).continuousOn.mul cf).integrableOn_compact isCompact_Icc

def coeff {n:ℕ} (F:V n→ℂ) (R:ℝ) (j:Fin n→ℕ) : ℂ :=
  (τ^n)⁻¹ * torusIntegral (fun w=>reciprocal j w*F w) 0 (fun _=>R)

def finiteSum {n:ℕ} (F:V n→ℂ) (R:ℝ) (s:Finset (Fin n→ℕ)) (z:V n) :=
  ∑ j∈s,coeff F R j*multi j z

theorem finite_integral {n:ℕ} {F:V n→ℂ} {R:ℝ} (hR:0<R) (c:ContinuousOn F (box n R))
    (s:Finset (Fin n→ℕ)) (z:V n) :
    TorusIntegrable (fun w=>(∑ j∈s,summand j (z,w))*F w) 0 (fun _=>R) ∧
    torusIntegral (fun w=>(∑ j∈s,summand j (z,w))*F w) 0 (fun _=>R)=τ^n*finiteSum F R s z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finiteSum,torusIntegral,TorusIntegrable]
  | @insert j s hj ih =>
    have integrable : TorusIntegrable (fun w=>multi j z*(reciprocal j w*F w)) 0 (fun _=>R) :=
      (integrable_reciprocal hR c j).const_mul (multi j z)
    have expand (w:V n) : (∑ k∈insert j s,summand k (z,w))*F w =
      multi j z*(reciprocal j w*F w)+(∑ k∈s,summand k (z,w))*F w := by
      rw [Finset.sum_insert hj,add_mul];simp [summand,mul_assoc]
    simp_rw [expand]
    refine ⟨integrable.add ih.1,?_⟩
    rw [torusIntegral_add integrable ih.1,torusIntegral_const_mul,ih.2]
    unfold finiteSum
    rw [Finset.sum_insert hj]
    unfold coeff
    have ne:τ≠0 := by simp [τ,Real.pi_ne_zero]
    field_simp

theorem approximate {n:ℕ} {R:ℝ} (hR:1<R) {F:V n→ℂ} (diff:DifferentiableOn ℂ F (box n R)) :
    ∀ ε>0, ∃ (s:Finset (Fin n→ℕ)),∀z∈box n 1,‖F z-finiteSum F R s z‖<ε := by
  have Rp:=zero_lt_one.trans hR
  have compact : IsCompact (box n R) := by rw [box_closed Rp.le];exact isCompact_closedBall _ _
  obtain ⟨B,b⟩:=compact.exists_bound_of_continuousOn diff.continuousOn
  let M:=max B 1
  have Mp:0<M := zero_lt_one.trans_le (le_max_right _ _)
  let C:ℝ:=(2*Real.pi)^n*R^n
  have Cp:0<C := by dsimp [C];positivity
  have tp : 0<‖τ^n‖ := norm_pos_iff.mpr (pow_ne_zero _ (by simp [τ,Real.pi_ne_zero]))
  intro ε ep
  let δ:=ε*‖τ^n‖/(2*C*M)
  have dp:0<δ := by unfold δ;positivity
  obtain ⟨s,hs⟩ := (Metric.tendstoUniformlyOn_iff.mp (uniform (n:=n) hR) δ dp).exists
  refine ⟨s,?_⟩
  intro z hz
  have zr : ∀i,‖z i‖<R := fun i=>(hz i).trans_lt hR
  let G (w:V n):=K z w*F w
  let Q (w:V n):=(∑ j∈s,summand j (z,w))*F w
  have actual:=evaluate Rp diff zr
  obtain ⟨qI,q⟩:=finite_integral Rp diff.continuousOn s z
  have h (θ:Fin n→ℝ) : ‖G (torusMap 0 (fun _=>R) θ)-Q (torusMap 0 (fun _=>R) θ)‖ ≤ δ*M := by
    let w:=torusMap (0:V n) (fun _=>R) θ
    have wt : ∀i,‖w i‖=R := fun i=>on_torus Rp.le θ i
    have close := hs (z,w) ⟨hz,wt⟩
    have diffK : ‖K z w - ∑ j∈s,summand j (z,w)‖ ≤ δ := by
      simpa [dist_eq_norm,norm_sub_rev] using close.le
    have wbox : w∈box n R := fun i=>(wt i).le
    change ‖K z w*F w - (∑ j∈s,summand j (z,w))*F w‖ ≤ _
    rw [←sub_mul,norm_mul]
    exact mul_le_mul diffK ((b w wbox).trans (le_max_left _ _)) (norm_nonneg _) dp.le
  have bound := norm_torusIntegral_le_of_norm_le_const (f:=fun w=>G w-Q w) (c:=(0:V n)) (R:=fun _=>R) h
  rw [torusIntegral_sub (integrable Rp diff.continuousOn zr) qI,actual,q,←mul_sub,norm_mul] at bound
  simp only [abs_of_pos Rp,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at bound
  change ‖τ^n‖*‖F z-finiteSum F R s z‖ ≤ C*(δ*M) at bound
  have id : C*(δ*M)=ε*‖τ^n‖/2 := by unfold δ;field_simp
  rw [id] at bound
  apply (mul_lt_mul_iff_right₀ tp).mp
  exact bound.trans_lt (by rw [mul_comm ε]; linarith only [mul_pos tp ep])

end ProductCauchy
