import RepresentingMoments
import MonomialProjection

noncomputable section
open Set MeasureTheory Metric Filter Complex
open scoped ENNReal ComplexConjugate
namespace PositiveDensity
open BidiscNormalization

def region (r : ℝ) := ball (r:ℂ) ((1-r)/2)
def mass (r:ℝ) := 2*Real.pi*volume.real (region r)
def raw (r:ℝ) (z : ℂ × ℂ) : ℝ := (region r).indicator (fun _=>poissonKernel 0 (r:ℂ) z.1) z.2
def density (r:ℝ) (z : ℂ × ℂ) : ℂ := (raw r z/mass r:ℝ)

theorem region_inside {r:ℝ} (hr : 0≤r) (hr1 : r<1) : region r ⊆ ball (0:ℂ) 1 := by
  intro z hz
  change dist z (r:ℂ)<(1-r)/2 at hz
  have h := dist_triangle z (r:ℂ) 0
  have rn : dist (r:ℂ) 0=r := by rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  rw [rn] at h
  exact (show dist z 0<1 by linarith)

theorem mass_pos {r:ℝ} (hr1 : r<1) : 0<mass r := by
  have m := measure_ball_pos (volume:Measure ℂ) (r:ℂ) (show 0<(1-r)/2 by linarith)
  have finite : (volume:Measure ℂ) (region r)<⊤ := measure_ball_lt_top
  exact mul_pos (by positivity) (ENNReal.toReal_pos m.ne' finite.ne)

theorem measurable_density (r:ℝ) : Measurable (density r) := by
  have M : Measurable fun z:ℂ × ℂ=>raw r z := by
    have eq : (raw r)=(Prod.snd ⁻¹' region r).indicator (fun z:ℂ × ℂ=>poissonKernel 0 (r:ℂ) z.1) := by
      funext z;by_cases h : z.2∈region r <;> simp [raw,Set.indicator,h]
    rw [eq];unfold poissonKernel;exact Measurable.indicator (by fun_prop) (measurable_snd measurableSet_ball)
  unfold density;fun_prop

theorem face_ae : ∀ᵐ p : ℝ × ℂ ∂faceMeasure, ‖p.2‖<1 := by
  have disk : ∀ᵐ z : ℂ ∂volume.restrict (ball (0:ℂ) 1), z∈ball (0:ℂ) 1 := ae_restrict_mem measurableSet_ball
  unfold faceMeasure
  have mp := Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Ioc (0:ℝ) (2*Real.pi))) (ν:=volume.restrict (ball (0:ℂ) 1))
  simpa [Metric.mem_ball,dist_zero_right] using mp.ae disk

theorem boundary_ae : ∀ᵐ z ∂surface, (‖z.1‖=1 ∧ ‖z.2‖<1) ∨ (‖z.1‖<1 ∧ ‖z.2‖=1) := by
  let E : Set (ℂ × ℂ) := {z|(‖z.1‖=1 ∧ ‖z.2‖<1) ∨ (‖z.1‖<1 ∧ ‖z.2‖=1)}
  have hm : MeasurableSet E := by
    have a := (measurable_fst.norm : Measurable (fun z:ℂ × ℂ=>‖z.1‖))
    have b := (measurable_snd.norm : Measurable (fun z:ℂ × ℂ=>‖z.2‖))
    exact ((measurableSet_eq_fun a measurable_const).inter (measurableSet_lt b measurable_const)).union
      ((measurableSet_lt a measurable_const).inter (measurableSet_eq_fun b measurable_const))
  change ∀ᵐ z ∂surface,z∈E
  rw [surface,ae_add_measure_iff]
  exact ⟨(ae_map_iff chart_continuous.aemeasurable (p:=fun z=>z∈E) hm).mpr (face_ae.mono (fun p hp=>Or.inl ⟨norm_exp_ofReal_mul_I _,hp⟩)),
    (ae_map_iff (continuous_swap.comp chart_continuous).aemeasurable (p:=fun z=>z∈E) hm).mpr (face_ae.mono (fun p hp=>Or.inr ⟨hp,norm_exp_ofReal_mul_I _⟩))⟩

theorem raw_bounds {r:ℝ} (hr : 0≤r) (hr1 : r<1) :
    ∀ᵐ z ∂surface, 0≤raw r z ∧ raw r z≤(1-r^2)/(1-r)^2 := by
  have mp : 0<1-r := by linarith
  have ps : 0≤1-r^2 := by nlinarith [mul_nonneg (show 0≤1+r by linarith) mp.le]
  filter_upwards [boundary_ae] with z hz
  by_cases hin : z.2∈region r
  · have h1 : ‖z.1‖=1 := hz.resolve_right (by intro h;have h2 := region_inside hr hr1 hin;rw [mem_ball,dist_zero_right,h.2] at h2;exact h2.false) |>.1
    have rn : ‖(r:ℂ)‖=r := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    have dn := norm_sub_norm_le z.1 (r:ℂ)
    rw [h1,rn] at dn
    simp only [raw,indicator_of_mem hin,poissonKernel,sub_zero,h1,rn,one_pow]
    exact ⟨div_nonneg ps (sq_nonneg _),div_le_div_of_nonneg_left ps (sq_pos_of_pos mp) ((sq_le_sq₀ mp.le (norm_nonneg _)).2 dn)⟩
  · rw [raw,indicator_of_notMem hin]
    exact ⟨le_rfl,div_nonneg ps (sq_nonneg _)⟩

theorem in_L2 {r:ℝ} (hr : 0≤r) (hr1 : r<1) : MemLp (density r) 2 surface := by
  let B := (1-r^2)/(1-r)^2/mass r
  apply MemLp.of_bound (measurable_density r).aestronglyMeasurable B
  filter_upwards [raw_bounds hr hr1] with z hz
  unfold density
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hz.1 (mass_pos hr1).le)]
  exact div_le_div_of_nonneg_right hz.2 (mass_pos hr1).le

def paired (r:ℝ) (j k : ℕ) (z:ℂ × ℂ) := density r z*(z.1^j*z.2^k)

theorem paired_meas (r:ℝ) (j k:ℕ) : Measurable (paired r j k) :=
  (measurable_density r).mul ((measurable_fst.pow_const _).mul (measurable_snd.pow_const _))

theorem paired_int {r:ℝ} (hr : 0≤r) (hr1 : r<1) (j k : ℕ) : Integrable (paired r j k) surface := by
  have one : MemLp (paired r j k) 1 surface := by
    apply MemLp.of_bound (paired_meas r j k).aestronglyMeasurable ((1-r^2)/(1-r)^2/mass r)
    filter_upwards [raw_bounds hr hr1,boundary_ae] with z hz hf
    have hb : ‖z.1‖≤1 ∧ ‖z.2‖≤1 := by rcases hf with h|h;exact ⟨h.1.le,h.2.le⟩;exact ⟨h.1.le,h.2.le⟩
    rw [paired,norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    · unfold density
      rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hz.1 (mass_pos hr1).le)]
      exact div_le_div_of_nonneg_right hz.2 (mass_pos hr1).le
    · rw [norm_mul,norm_pow,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hb.1) (by positivity) (pow_le_one₀ (norm_nonneg _) hb.2)
  exact memLp_one_iff_integrable.mp one

theorem moments {r:ℝ} (hr : 0≤r) (hr1 : r<1) (j k : ℕ) :
    (∫ z, paired r j k z ∂surface)=(r:ℂ)^(j+k) := by
  let angle := fun t:ℝ=>(poissonKernel 0 (r:ℂ) (exp ((t:ℂ)*I))) • (exp ((t:ℂ)*I))^j
  let disc := (region r).indicator (fun z:ℂ=>z^k)
  have sw := continuous_swap.comp chart_continuous
  have main (p:ℝ × ℂ) : paired r j k (chart p)=(mass r:ℂ)⁻¹*(angle p.1*disc p.2) := by
    by_cases h : p.2∈region r <;> simp [paired,density,raw,chart,Set.indicator,angle,disc,h] <;> ring
  have opp (p:ℝ × ℂ) : paired r j k ((Prod.swap ∘ chart) p)=0 := by
    have h : exp ((p.1:ℂ)*I) ∉ region r := by
      intro h
      have h' := region_inside hr hr1 h
      rw [mem_ball,dist_zero_right,norm_exp_ofReal_mul_I] at h';exact h'.false
    simp [paired,density,raw,chart,Set.indicator,h]
  have discI : (∫ z in ball (0:ℂ) 1, disc z)=(volume.real (region r)) • (r:ℂ)^k := by
    calc
      _ = ∫ z in ball (0:ℂ) 1 ∩ region r, z^k :=
        setIntegral_indicator (s:=ball (0:ℂ) 1) (t:=region r) (f:=fun z:ℂ=>z^k) measurableSet_ball
      _ = _ := by rw [inter_eq_right.mpr (region_inside hr hr1)];exact RepresentingMoments.disc_mean _ _ _
  have a := (integrable_add_measure.mp (paired_int hr hr1 j k)).1
  have b := (integrable_add_measure.mp (paired_int hr hr1 j k)).2
  rw [surface,integral_add_measure a b,integral_map chart_continuous.aemeasurable (paired_meas _ _ _).aestronglyMeasurable,
    integral_map sw.aemeasurable (paired_meas _ _ _).aestronglyMeasurable]
  simp_rw [main,opp]
  rw [integral_zero,add_zero,integral_const_mul,faceMeasure,integral_prod_mul,discI]
  change _ * ((∫ t in Ioc 0 (2*Real.pi), (poissonKernel 0 (r:ℂ) (exp ((t:ℂ)*I))) • (exp ((t:ℂ)*I))^j)*_) = _
  rw [RepresentingMoments.arc_poisson hr hr1,pow_add]
  have mm : (mass r:ℂ)≠0 := by exact_mod_cast (mass_pos hr1).ne'
  field_simp [mm]
  unfold mass;simp only [real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat];ring

theorem normalized {r:ℝ} (hr : 0≤r) (hr1 : r<1) : (∫ z, ‖density r z‖ ∂surface)=1 := by
  have eq : (fun z=>((‖density r z‖:ℝ):ℂ)) =ᵐ[surface] paired r 0 0 := by
    filter_upwards [raw_bounds hr hr1] with z hz
    simp only [paired,pow_zero,mul_one,density,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hz.1 (mass_pos hr1).le)]
  have h := integral_congr_ae eq
  rw [integral_complex_ofReal,moments hr hr1] at h
  simpa using congrArg Complex.re h

end PositiveDensity
