/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import MaximalAverages
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace SpherePoisson

/-- A strict superlevel inherited eventually by each point passes to the limit
under a convergent sequence of bounds on the measures. -/
theorem strict_measure_closure {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (E : Set X) (F : ℕ → Set X) {level : ℝ} (hp : 0 < level)
    {bound : ℕ → ℝ} {b : ℝ} (hb : Tendsto bound atTop (𝓝 b))
    (inh : ∀ x ∈ E, ∀ᶠ j in atTop, x ∈ F j)
    (weak : ∀ j, level * ν.real (F j) ≤ bound j) : level * ν.real E ≤ b := by
  let G := fun k : ℕ => ⋂ j ≥ k, F j
  have mono : Monotone G := by
    intro a b h x mem
    simp only [G,mem_iInter] at *
    exact fun j hj => mem j (h.trans hj)
  have inc : E ⊆ ⋃ k, G k := by
    intro x hx
    obtain ⟨k, hk⟩ := eventually_atTop.1 (inh x hx)
    exact mem_iUnion.mpr ⟨k,by simpa [G] using hk⟩
  have each (k:ℕ) : level * ν.real (G k) ≤ b := by
    apply ge_of_tendsto hb
    filter_upwards [eventually_ge_atTop k] with j hj
    have sub : G k ⊆ F j := fun x hx => (mem_iInter.mp (mem_iInter.mp hx j)) hj
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) hp.le).trans (weak j)
  have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
    (tendsto_measure_iUnion_atTop (μ:=ν) mono)
  have le : level * ν.real (⋃ k,G k) ≤ b :=
    le_of_tendsto (tendsto_const_nhds.mul lim) (Eventually.of_forall each)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono inc) hp.le).trans le

/-- L¹ closure of the intrinsic spherical cap weak estimate, with the same
coefficient. At each pole a single positive-radius cap witnesses a strict
exceedance. The witness can depend on the pole. -/
theorem intrinsic_weak_limit {n:ℕ} (f:S n → ℝ) (hf:Integrable f (μ n))
    (F:ℕ → S n → ℝ) (hF:∀ j,Integrable (F j) (μ n))
    (conv:Tendsto (fun j => ∫⁻ x, ‖F j x-f x‖ₑ ∂μ n) atTop (𝓝 0))
    {level K:ℝ} (hp:0<level)
    (weak:∀ j,level*(μ n).real {x | ENNReal.ofReal level < intrinsicMaximal x (F j)}
      ≤ K*∫ x,F j x ∂μ n) :
    level*(μ n).real {x | ENNReal.ofReal level < intrinsicMaximal x f}
      ≤ K*∫ x,f x ∂μ n := by
  apply strict_measure_closure (μ n) _ _ hp
    (tendsto_const_nhds.mul (tendsto_integral_of_L1 f hf.1 (Eventually.of_forall hF) conv)) _ weak
  intro x hx
  change ENNReal.ofReal level < intrinsicMaximal x f at hx
  unfold intrinsicMaximal at hx
  obtain ⟨θ,ht⟩ := lt_iSup_iff.mp hx
  let s := AngularCaps.ball x θ
  have lim := (tendsto_setIntegral_of_L1 f hf.1 (Eventually.of_forall hF) conv s).div_const ((μ n).real s)
  have strict : level < (∫ y in s,f y ∂μ n)/(μ n).real s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le).mp ht
  filter_upwards [lim.eventually (Ioi_mem_nhds strict)] with j hj
  unfold intrinsicMaximal
  apply lt_iSup_iff.2
  exact ⟨θ, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le).mpr hj⟩

end SpherePoisson
