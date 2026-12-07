import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped Interval ENNReal
namespace PositiveBidisc

/-- Unweighted integration in the radial deficit, before restoring disk area. -/
def unitRadial:Measure ℝ:=volume.restrict (Ioc 0 1)
instance : IsFiniteMeasure unitRadial:=by unfold unitRadial;infer_instance

def profile(t a u:ℝ):ℝ:=u^(-a)/(t+u)

theorem weight_integral {t a:ℝ}(tp:0<t)(tu:t≤1)(ap:0<a)(au:a<1):
    Integrable (profile t a) unitRadial ∧
    (∫u,profile t a u ∂unitRadial)≤(1/(1-a)+1/a)*t^(-a):=by
  let f:=profile t a
  let lo(u:ℝ):=u^(-a)/t
  let hi(u:ℝ):=u^(-a-1)
  have lowInt:IntervalIntegrable lo volume 0 t:= (intervalIntegral.intervalIntegrable_rpow' (by linarith :-1< -a)).div_const t
  have cc:ContinuousOn hi (uIcc t 1):=by
    rw [uIcc_of_le tu]
    exact continuous_id.continuousOn.rpow_const (fun u hu=>Or.inl (tp.trans_le hu.1).ne')
  have highInt:=cc.intervalIntegrable (μ:=volume)
  have lowMinor(u:ℝ)(hu:u∈Icc (0:ℝ) t):f u≤lo u:=by
    dsimp [f,lo,profile];exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu.1 _) tp (by linarith [hu.1])
  have highMinor(u:ℝ)(hu:u∈Icc t 1):f u≤hi u:=by
    have up:0<u:=tp.trans_le hu.1
    dsimp [f,hi,profile];rw [Real.rpow_sub_one up.ne'];exact div_le_div_of_nonneg_left (Real.rpow_nonneg up.le _) up (by linarith)
  have meas:Measurable f:=by unfold f profile;fun_prop
  have ilo:IntervalIntegrable f volume 0 t:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le] at lowInt ⊢
    apply lowInt.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f,profile];positivity [hu.1]:0≤f u)]
    exact lowMinor u ⟨hu.1.le,hu.2⟩
  have ihi:IntervalIntegrable f volume t 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le tu] at highInt ⊢
    apply highInt.mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f,profile];positivity [tp.trans hu.1]:0≤f u)]
    exact highMinor u ⟨hu.1.le,hu.2⟩
  have low:=intervalIntegral.integral_mono_on (μ:=volume) tp.le ilo lowInt lowMinor
  have high:=intervalIntegral.integral_mono_on (μ:=volume) tu ihi highInt highMinor
  have both:Integrable f unitRadial:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (ilo.trans ihi)
  refine ⟨both,?_⟩
  change (∫u in Ioc (0:ℝ) 1,f u)≤_
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_add_adjacent_intervals ilo ihi]
  apply (add_le_add low high).trans
  have a0:0<1-a:=by linarith
  have nozero:(0:ℝ)∉uIcc t 1:=by rw [uIcc_of_le tu];exact fun k=>tp.not_ge k.1
  have loVal:(∫u in (0:ℝ)..t,lo u)=t^(-a)/(1-a):=by
    unfold lo;rw [intervalIntegral.integral_div,integral_rpow (Or.inl (by linarith :-1< -a)),Real.zero_rpow (by linarith : -a+1≠0),sub_zero,Real.rpow_add_one tp.ne',show -a+1=1-a by ring];field_simp [tp.ne',a0.ne'] <;> ring
  have hiVal:(∫u in t..1,hi u)=(t^(-a)-1)/a:=by
    unfold hi;rw [integral_rpow (Or.inr ⟨by linarith,nozero⟩),sub_add_cancel,Real.one_rpow];field_simp [ap.ne'];ring
  rw [loVal,hiVal]
  have le:(t^(-a)-1)/a≤t^(-a)/a:=by apply div_le_div_of_nonneg_right _ ap.le;linarith
  linarith only [le,show (1/(1-a)+1/a)*t^(-a)=t^(-a)/(1-a)+t^(-a)/a by ring]

end PositiveBidisc
