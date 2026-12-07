/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import SmallPoisson

noncomputable section
open Set MeasureTheory Metric Real Filter
open SphericalCapBounds ConeSurface CapCoordinates
namespace SpherePoisson

theorem positive_kernel {n:ℕ} (hn:2≤n) {r:ℝ} (rr:r∈Ico 0 1) (x y:S n) : 0<kernel r x y := by
  have q:=denominator_bounds rr.1 x y
  have vp:0<‖r • (x:E n)-(y:E n)‖:=(sub_pos.mpr rr.2).trans_le q.1
  have num:0<1-r^2:=by nlinarith [mul_pos (sub_pos.mpr rr.2) (show 0<1+r by linarith [rr.1])]
  exact div_pos num (mul_pos (area_pos hn) (pow_pos vp _))

theorem continuous_kernel {n:ℕ} (hn:2≤n) {r:ℝ} (rr:r∈Ico 0 1) (x:S n) : Continuous (kernel r x) := by
  unfold kernel
  apply Continuous.div continuous_const (continuous_const.mul (((continuous_const.sub continuous_subtype_val).norm).pow n))
  intro y
  have b:=(sub_pos.mpr rr.2).trans_le (denominator_bounds rr.1 x y).1
  exact mul_ne_zero (area_pos hn).ne' (pow_ne_zero _ b.ne')

theorem integral_from_pointwise {n:ℕ} (hn:2≤n) {r:ℝ} (rr:r∈Ico 0 1) (x:S n) {t B:ℝ} (bp:0≤B)
    (low:∀y∈ClosedCaps.closed x t,1≤B*((μ n).real (ClosedCaps.closed x t)*kernel r x y)) (f:S n→ℝ)
    (integ:Integrable f (μ n)) (pos:0≤ᵐ[μ n] f) :
    (∫y in ClosedCaps.closed x t,f y ∂μ n)/(μ n).real (ClosedCaps.closed x t) ≤ B*extension f r x := by
  let K:=kernel r x
  have ct:Continuous K:=continuous_kernel hn rr x
  obtain ⟨b,bd⟩:=isCompact_univ.exists_bound_of_continuousOn ct.continuousOn
  have ik:Integrable (fun y=>K y*f y) (μ n):=integ.bdd_mul ct.aestronglyMeasurable (Eventually.of_forall (fun y=>bd y (mem_univ y)))
  have pk:∀ᵐ y ∂μ n,0≤K y*f y:=pos.mono (fun y h=>mul_nonneg (positive_kernel hn rr x y).le h)
  let A:=(μ n).real (ClosedCaps.closed x t)
  have ap:0≤A:=measureReal_nonneg
  have extp:0≤extension f r x:=integral_nonneg_of_ae pk
  rcases ap.eq_or_lt with nil|strict
  · rw [←show 0=(μ n).real (ClosedCaps.closed x t) from nil,div_zero]
    exact mul_nonneg bp extp
  · apply (div_le_iff₀ strict).mpr
    have ms:MeasurableSet (ClosedCaps.closed x t):=(isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
    have first:(∫y in ClosedCaps.closed x t,f y ∂μ n)≤(B*A)*(∫y in ClosedCaps.closed x t,K y*f y ∂μ n):=by
      rw [←integral_const_mul]
      apply integral_mono_ae integ.integrableOn (ik.integrableOn.const_mul _)
      filter_upwards [ae_restrict_of_ae pos,ae_restrict_mem ms] with y good member
      have h:=mul_le_mul_of_nonneg_right (low y member) good
      simpa only [one_mul,mul_assoc] using h
    calc _ ≤ _:=first
         _ ≤ (B*A)*(∫y,K y*f y ∂μ n):=mul_le_mul_of_nonneg_left (setIntegral_le_integral ik pk) (mul_nonneg bp ap)
         _ = _:=by unfold extension;ring

def smallRadius (n:ℕ) (t:ℝ):=1-t/Real.sqrt (n:ℝ)
def middleRadius (t:ℝ):=1-t^2/2

/-- The geometric cap estimate with the actual lower coefficient 1/(4πe). -/
theorem measured_li_explicit {n:ℕ} (hn:2≤n) (x:S n) {t:ℝ} (tp:0<t) (t2:t≤Real.sqrt 2) :
    (1/(4*Real.pi*Real.exp 1))*area n*(sine t)^(n-1) ≤
      (μ n).real (ClosedCaps.closed x t)*Real.sqrt (shape n t) := by
  let c : ℝ := 1/(4*Real.pi*Real.exp 1)
  have raw := explicit_li_cap_bound n hn t tp t2
  have h : c*area n*(shape n t)^(-(1:ℝ)/2)*(t^2*(1-t^2/4))^(((n:ℝ)-1)/2)≤(μ n).real (ClosedCaps.closed x t) := by
    change _ ≤ (ClosedCaps.sigma n).real (ClosedCaps.closed x t)
    rw [ClosedCaps.formula hn x tp.le (t2.trans (by norm_num)),area,ConeSurface.total (by omega)]
    exact raw
  obtain ⟨sp,_,_,sq⟩:=sine_values tp t2
  have hp:=(shape_values hn tp t2).1
  have power: (t^2*(1-t^2/4))^(((n:ℝ)-1)/2)=(sine t)^(n-1):=by
    rw [←sq,←Real.rpow_natCast,←Real.rpow_mul sp.le,←Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring
  rw [power,show -(1:ℝ)/2= -(1/2) by ring,Real.rpow_neg hp.le,←Real.sqrt_eq_rpow] at h
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp
  calc _=c*area n*(Real.sqrt (shape n t))⁻¹*(sine t)^(n-1) := by ring
       _≤_ := h

/-- The radius-by-radius inequality (1-4) with the same numeric coefficient
in the three ranges, including both common endpoints. -/
theorem li_1_4_numeric :
    ∀(n:ℕ) (_:2≤n) (x:S n) (f:S n→ℝ), Integrable f (μ n)→0≤ᵐ[μ n] f→
      ∀t:ℝ,0<t→t≤2→
      let avg:=(∫y in ClosedCaps.closed x t,f y ∂μ n)/(μ n).real (ClosedCaps.closed x t)
      (t≤1/Real.sqrt (n:ℝ) → avg≤1000*(n:ℝ)*extension f (smallRadius n t) x) ∧
      (1/Real.sqrt (n:ℝ)≤t → t≤Real.sqrt (2*(1-1/(n:ℝ))) →
          avg≤1000*(Real.sqrt (shape n t)/t)*extension f (middleRadius t) x) ∧
      (Real.sqrt (2*(1-1/(n:ℝ)))≤t → avg≤1000*extension f (1/(n:ℝ)) x) := by
  let c : ℝ := 1/(4*Real.pi*Real.exp 1)
  have cp : 0<c := by dsimp [c];positivity
  have fp : 0<fraction := by unfold fraction;positivity
  have rel : c=4*fraction := by unfold c fraction;ring
  have b : 2*Real.exp 1 < 1000*fraction := by
    apply (div_lt_iff₀ fp).mp
    linarith only [numerical_bound]
  have cs : 2*Real.exp 1/c ≤ 1000 := (div_le_iff₀ cp).mpr (by rw [rel];linarith only [b,fp])
  have cm : 2/c ≤ 1000 := by
    apply (div_le_iff₀ cp).mpr
    have e : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
    exact (show 2 ≤ 2*Real.exp 1 by linarith).trans ((div_le_iff₀ cp).mp cs)
  intro n hn x f int pos t tp high
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have rr:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr np
  have nn:(2:ℝ)≤n:=by exact_mod_cast hn
  have su:1/Real.sqrt (n:ℝ)≤1:=by apply (div_le_iff₀ rr).mpr;rw [one_mul];rw [Real.le_sqrt (by norm_num) np.le];linarith
  have root2:(1:ℝ)≤Real.sqrt 2:=by norm_num [Real.le_sqrt]
  have extent {r:ℝ} (hg:r∈Ico 0 1):0≤extension f r x :=
    integral_nonneg_of_ae (pos.mono fun y h=>mul_nonneg (positive_kernel hn hg x y).le h)
  constructor
  · intro st
    have t2:=st.trans (su.trans root2)
    have r:smallRadius n t∈Ico 0 1:=by
      have q:t/Real.sqrt (n:ℝ)≤1:=by rw [div_le_one rr];exact (st.trans su).trans (by rw [Real.le_sqrt (by norm_num) np.le];linarith)
      exact ⟨sub_nonneg.mpr q,sub_lt_self _ (div_pos tp rr)⟩
    apply le_trans (integral_from_pointwise hn r x (B:=(2*Real.exp 1/c)*(n:ℝ)) (by positivity)
      (fun y hy=>small_bound cp hn x y tp st t2 hy (measured_li_explicit hn x tp t2)) f int pos)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cs np.le) (extent r)
  constructor
  · intro _ high
    have t2:t≤Real.sqrt 2:=high.trans (Real.sqrt_le_sqrt (by linarith [one_div_pos.mpr np]))
    have r:middleRadius t∈Ico 0 1:=by
      have sq:=pow_le_pow_left₀ tp.le t2 2
      rw [Real.sq_sqrt (by norm_num)] at sq
      exact ⟨by unfold middleRadius;linarith,by unfold middleRadius;nlinarith [sq_pos_of_pos tp]⟩
    apply le_trans (integral_from_pointwise hn r x (B:=(2/c)*(Real.sqrt (shape n t)/t)) (by positivity)
      (fun y hy=>middle_bound cp hn x y tp t2 hy (measured_li_explicit hn x tp t2)) f int pos)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cm (by positivity)) (extent r)
  · intro lo
    have r:1/(n:ℝ)∈Ico 0 1:=⟨(radius hn).1.le,lt_of_le_of_lt (radius hn).2 (by norm_num)⟩
    obtain ⟨u,_,ult,geom⟩ := equation_six
    have fpos : 0 < fraction := by unfold fraction; positivity
    have apos := (mul_pos fpos (area_pos hn)).trans_le (measured_fraction hn x lo high)
    apply integral_from_pointwise hn r x (by norm_num : 0≤(1000:ℝ)) _ f int pos
    intro y _
    have prod := mul_pos apos (positive_kernel hn r x y)
    have low := (div_lt_iff₀ prod).mp (geom n hn x y t lo high)
    exact low.le.trans (mul_le_mul_of_nonneg_right ult.le prod.le)

theorem li_1_4 :
    ∃C:ℝ,0<C ∧ ∀(n:ℕ) (_:2≤n) (x:S n) (f:S n→ℝ), Integrable f (μ n)→0≤ᵐ[μ n] f→
      ∀t:ℝ,0<t→t≤2→
      let avg:=(∫y in ClosedCaps.closed x t,f y ∂μ n)/(μ n).real (ClosedCaps.closed x t)
      (t≤1/Real.sqrt (n:ℝ) → avg≤C*(n:ℝ)*extension f (smallRadius n t) x) ∧
      (1/Real.sqrt (n:ℝ)≤t → t≤Real.sqrt (2*(1-1/(n:ℝ))) →
          avg≤C*(Real.sqrt (shape n t)/t)*extension f (middleRadius t) x) ∧
      (Real.sqrt (2*(1-1/(n:ℝ)))≤t → avg≤C*extension f (1/(n:ℝ)) x) := ⟨1000,by norm_num,li_1_4_numeric⟩

end SpherePoisson
