import SzegoEvaluation

noncomputable section
open Set Filter MeasureTheory Metric Complex Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace HardyDilation
open HardyDensity ProductCauchy PolydiscMoments

def polyLift {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) : L2 n := ∑ j∈s,c j • mode j

theorem norm_polynomial {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    ‖polyLift s c‖^2=∑ j∈s,‖c j‖^2*‖mode j‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyLift]
  | @insert j s hj ih =>
    have ortho:⟪c j • mode j,polyLift s c⟫_ℂ=0 := by
      unfold polyLift
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have ne:j≠k:=fun e=>hj (e.symm ▸ hk)
      rw [inner_smul_left,inner_smul_right,modes_orthogonal ne];ring
    have py:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho
    simp only [←sq] at py
    rw [show polyLift (insert j s) c=c j • mode j+polyLift s c by simp [polyLift,hj],Finset.sum_insert hj,
      py,ih,norm_smul,mul_pow]

def weighted {n:ℕ} (c:(Fin n→ℕ)→ℂ) (r:ℝ) (j:Fin n→ℕ):= c j*(r:ℂ)^(∑ i,j i)

theorem polynomial_contraction {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) {r:ℝ} (hr:r∈Icc 0 1) :
    ‖polyLift s (weighted c r)‖≤‖polyLift s c‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_polynomial,norm_polynomial]
  apply Finset.sum_le_sum
  intro j _
  have small:‖weighted c r j‖≤‖c j‖ := by
    rw [weighted,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (weighted c r j),norm_nonneg (c j)]) small) (sq_nonneg _)

theorem polynomial_limit {n:ℕ} (s:Finset (Fin n→ℕ)) (c:(Fin n→ℕ)→ℂ) :
    Tendsto (fun r:ℝ=>polyLift s (weighted c r)) (𝓝[<] 1) (𝓝 (polyLift s c)) := by
  have ct:Continuous (fun r:ℝ=>polyLift s (weighted c r)):=by unfold polyLift weighted;fun_prop
  have e:weighted c 1=c:=by funext j; simp [weighted]
  simpa only [e] using (ct.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto

end HardyDilation
