/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter Topology
namespace SphereTimeMeans

/-- A positive-time measure is controlled on every initial interval by the maximal
    time-average bound. Every nonnegative decreasing time weight inherits that bound. -/
theorem decreasing_weight {μ:Measure ℝ} {K:ℝ≥0∞}
    (massBound:∀r>0,μ (Ioc 0 r)≤K*ENNReal.ofReal r)
    {w:ℝ→ℝ} (wm:Measurable w) (nn:∀t>0,0≤w t)
    (decr:AntitoneOn w (Ioi 0)) (decay:Tendsto w atTop (𝓝 0)) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (w t) ∂μ ≤
      K*∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (w t) := by
  let ray:=Ioi (0:ℝ)
  have nonnegative (ν:Measure ℝ):0≤ᵐ[ν.restrict ray] w:=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht=>nn t ht)
  have tail_meas:Measurable (fun s:ℝ=>(volume.restrict ray) {t:ℝ|s<w t}):=
    Antitone.measurable (fun _ _ hst=>measure_mono (fun _ h=>lt_of_le_of_lt hst h))
  rw [lintegral_eq_lintegral_meas_lt (μ.restrict ray) (nonnegative μ) wm.aemeasurable,
    lintegral_eq_lintegral_meas_lt (volume.restrict ray) (nonnegative volume) wm.aemeasurable,
    ← lintegral_const_mul _ tail_meas]
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  let S:={t:ℝ|s<w t}∩ray
  have sm:MeasurableSet {t:ℝ|s<w t}:=measurableSet_lt measurable_const wm
  rw [Measure.restrict_apply sm,Measure.restrict_apply sm]
  change μ S≤K*volume S
  rcases S.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨N,hN⟩:=eventually_atTop.mp (decay.eventually_lt_const (show 0<s from hs))
  have sb:BddAbove S:=⟨N,fun t h=>le_of_not_ge fun g=>lt_asymm h.1 (hN t g)⟩
  let r:=sSup S
  obtain ⟨t,ht⟩:=ne
  have pos:0<r:=ht.2.trans_le (le_csSup sb ht)
  have sub:S⊆Ioc 0 r:=fun t ht=>⟨ht.2,le_csSup sb ht⟩
  have inward:Ioo 0 r⊆S:=by
    intro u hu
    obtain ⟨v,hv,uv⟩:=exists_lt_of_lt_csSup ⟨t,ht⟩ hu.2
    exact ⟨hv.1.trans_le (decr hu.1 hv.2 uv.le),hu.1⟩
  have lower:ENNReal.ofReal r≤volume S:=by
    simpa [Real.volume_Ioo] using measure_mono (μ:=volume) inward
  exact (measure_mono sub).trans ((massBound _ pos).trans (mul_le_mul_right lower K))

end SphereTimeMeans
