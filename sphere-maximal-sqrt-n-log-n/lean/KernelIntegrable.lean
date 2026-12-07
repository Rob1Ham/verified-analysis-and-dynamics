/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import KernelDensity
noncomputable section
open Set Metric Filter MeasureTheory Real
open scoped NNReal ENNReal Topology
namespace SphereZonal
open SpherePoisson SphereExtension

private theorem datum_integrable {m : ℕ} (f : SpaceL1 m) (u : SpaceC m) :
    Integrable (fun y => u y * f y) (μ (m+1)) :=
  (L1.integrable_coeFn f).bdd_mul u.continuous.aestronglyMeasurable
    (.of_forall u.norm_coe_le_norm)

private theorem datum_bound {m : ℕ} (f : SpaceL1 m) (u : SpaceC m) :
    ‖∫ y, u y * f y ∂μ (m+1)‖ ≤ ‖u‖ * ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  rw [L1.norm_eq_integral_norm, ←integral_const_mul]
  apply integral_mono (datum_integrable f u).norm ((L1.integrable_coeFn f).norm.const_mul _)
  intro y
  change ‖u y*f y‖≤‖u‖*‖f y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm y) (norm_nonneg _)

private def datumTest {m : ℕ} (f : SpaceL1 m) : SpaceC m →L[ℝ] ℝ := by
  let L : SpaceC m →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ y, u y * f y ∂μ (m+1)
      map_add' := fun u v => by
        change (∫ y, (u y+v y)*f y ∂μ (m+1))=_
        simp only [add_mul,integral_add (datum_integrable f u) (datum_integrable f v)]
      map_smul' := fun a u => by
        change (∫ y, (a*u y)*f y ∂μ (m+1))=a*(∫ y, u y*f y ∂μ (m+1))
        simp only [mul_assoc,integral_const_mul] }
  exact L.mkContinuous ‖f‖ (fun u => (datum_bound f u).trans_eq (mul_comm ..))

/-- An integral kernel continuous on the compact product sends each L¹ class to an
everywhere-defined continuous representative. -/
def smooth {m : ℕ} (K : KernelSpace (m+1)) (f : SpaceL1 m) : SpaceC m :=
  ⟨fun x => datumTest f (K.curry x), (datumTest f).continuous.comp K.curry.continuous⟩

theorem smooth_apply {m : ℕ} (K : KernelSpace (m+1)) (f : SpaceL1 m) (x : Surface m) :
    smooth K f x = ∫ y, K (x,y)*f y ∂μ (m+1) := rfl

def kernelOperator {m : ℕ} (K : KernelSpace (m+1)) : SpaceL1 m →L[ℝ] SpaceC m := by
  let L : SpaceL1 m →ₗ[ℝ] SpaceC m :=
    { toFun := smooth K
      map_add' := fun f g => by
        ext x
        simp only [ContinuousMap.add_apply,smooth_apply]
        have fi : Integrable (fun y => K (x,y)*f y) (μ (m+1)) := datum_integrable f (K.curry x)
        have gi : Integrable (fun y => K (x,y)*g y) (μ (m+1)) := datum_integrable g (K.curry x)
        rw [←integral_add fi gi]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y h
        change _ = K (x,y)*f y + K (x,y)*g y
        rw [h,Pi.add_apply,mul_add]
      map_smul' := fun a f => by
        ext x
        simp only [ContinuousMap.smul_apply,smooth_apply,RingHom.id_apply,smul_eq_mul,←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a f] with y h
        rw [h,Pi.smul_apply,smul_eq_mul];ring }
  exact L.mkContinuous ‖K‖ (fun f => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro x
      apply (datum_bound f (K.curry x)).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
      exact (ContinuousMap.norm_le _ (norm_nonneg K)).mpr (fun y => K.norm_coe_le_norm (x,y)))

theorem kernelOperator_input {m : ℕ} (K : KernelSpace (m+1)) {f : Surface m → ℝ}
    (hf : Integrable f (μ (m+1))) (x : Surface m) :
    kernelOperator K (hf.toL1 f) x = ∫ y, K (x,y)*f y ∂μ (m+1) := by
  change (∫ y, K (x,y)*(hf.toL1 f) y ∂μ (m+1)) = _
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with y hy
  rw [hy]

/-- The continuous result of integrating the constructed heat density represents
the previously constructed L¹ semigroup for every signed class. -/
theorem heatL1_density {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (f : SpaceL1 m) :
    inclusion m (kernelOperator (density (show 2≤m+1 by omega) (t:ℝ)) f) = heatL1 hm t f := by
  have hn : 2≤m+1 := by omega
  let K := density hn (t:ℝ)
  let O := kernelOperator K
  apply (dense_orbitL1 hm).induction_on (p:=fun f => inclusion m (O f) = heatL1 hm t f) f
  · exact isClosed_eq ((inclusion m).continuous.comp O.continuous) (heatL1 hm t).continuous
  · intro A
    let u := observedC 0 A
    change inclusion m (O (inclusion m u)) = heatL1 hm t (inclusion m u)
    rw [←heat_compatibility]
    congr 1
    ext x
    rw [heatC_density hm ht]
    change (∫ y, K (x,y)*inclusion m u y ∂μ (m+1)) = _
    apply integral_congr_ae
    filter_upwards [inclusion_ae u] with y hy
    change K (x,y) * inclusion m u y = K (x,y) * u y
    rw [hy]

/-- Lemma 4 has equality for each nonnegative integrable datum. -/
theorem heatL1_positive_norm {m : ℕ} (hm : 1≤m) (t : ℝ≥0) (f : SpaceL1 m)
    (hf : ∀ᵐ y ∂μ (m+1), 0≤f y) : ‖heatL1 hm t f‖ = ‖f‖ := by
  have pos := heatL1_nonnegative hm t hf
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  calc
    _ = ∫ y, heatL1 hm t f y ∂μ (m+1) := integral_congr_ae (pos.mono (fun y h => Real.norm_of_nonneg h))
    _ = ∫ y, f y ∂μ (m+1) := heatL1_mass hm t f
    _ = _ := (integral_congr_ae (hf.mono (fun y h => Real.norm_of_nonneg h))).symm

/-- The bound from equation (19) applies at every pole even if the datum is
bounded only almost everywhere. -/
theorem kernel_essential_bound {m : ℕ} (hm : 1≤m) {t : ℝ≥0} (ht : 0<t) (f : SpaceL1 m)
    (B : ℝ) (b : ∀ᵐ y ∂μ (m+1), ‖f y‖≤B) (x : Surface m) :
    ‖kernelOperator (density (show 2≤m+1 by omega) (t:ℝ)) f x‖ ≤ B := by
  let K := row hm (t:ℝ) x
  have mass : (∫ y, K y ∂μ (m+1))=1 := (density_masses hm ht x).1
  have ki := K.continuous.integrable_of_hasCompactSupport (μ:=μ (m+1)) (HasCompactSupport.of_compactSpace _)
  change ‖∫ y, K y*f y ∂μ (m+1)‖≤B
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ y, K y*B ∂μ (m+1) := by
      apply integral_mono_ae (datum_integrable f K).norm (ki.mul_const _)
      filter_upwards [b] with y hy
      have p : 0≤K y := density_nonnegative hm ht x y
      change ‖K y*f y‖≤K y*B
      rw [norm_mul,Real.norm_of_nonneg p]
      exact mul_le_mul_of_nonneg_left hy p
    _ = _ := by rw [integral_mul_const,mass,one_mul]

end SphereZonal
