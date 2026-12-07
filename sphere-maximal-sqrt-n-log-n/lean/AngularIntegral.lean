/- Released under Apache 2.0 (see LICENSE-Apache-2.0.txt). -/
import RadialSlices
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal Interval
namespace AngularIntegral
open CapCoordinates ConeSurface RadialSlices SphericalCapBounds

theorem polar_mem {r u θ:ℝ} (rp:0<r) (uI:u∈Ioo (-Real.pi) Real.pi)
    (tp:0<θ) (tpi:θ≤Real.pi) :
    polarCoord.symm (r,u)∈P (Real.cos θ) ↔ (r,u)∈Ioo (0:ℝ) 1 ×ˢ Ioo 0 θ := by
  change (0<r*Real.sin u ∧ 0<(r*Real.cos u)^2+(r*Real.sin u)^2 ∧
    (r*Real.cos u)^2+(r*Real.sin u)^2<1 ∧ Real.cos θ*Real.sqrt ((r*Real.cos u)^2+(r*Real.sin u)^2)<r*Real.cos u) ↔ _
  have simpNorm : (r*Real.cos u)^2+(r*Real.sin u)^2=r^2 := by
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [simpNorm,Real.sqrt_sq rp.le,mul_pos_iff_of_pos_left rp,mul_comm (Real.cos θ),mul_lt_mul_iff_right₀ rp]
  have angle : 0<Real.sin u ↔ 0<u := by
    constructor
    · intro h;by_contra! bad;exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le bad uI.1.le).not_gt h
    · intro h; exact Real.sin_pos_of_pos_of_lt_pi h uI.2
  rw [angle]
  constructor
  · rintro ⟨up,_,r1,co⟩
    have lt : u<θ := by
      by_contra! h
      exact (Real.strictAntiOn_cos.antitoneOn ⟨tp.le,tpi⟩ ⟨up.le,uI.2.le⟩ h).not_gt co
    exact ⟨⟨rp,by nlinarith [sq_nonneg (r-1)]⟩,up,lt⟩
  · rintro ⟨⟨_,r1⟩,up,ut⟩
    exact ⟨up,sq_pos_of_pos rp,by nlinarith [mul_pos (sub_pos.mpr r1) (show 0<1+r by linarith)],
      Real.strictAntiOn_cos ⟨up.le,uI.2.le⟩ ⟨tp.le,tpi⟩ ut⟩

theorem integral {k:ℕ} {θ:ℝ} (tp:0<θ) (tpi:θ≤Real.pi) :
    (∫ p in P (Real.cos θ),p.2^k)=(1/((k:ℝ)+2)) * ∫ u in (0:ℝ)..θ,(Real.sin u)^k := by
  classical
  let V := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let U := Ioo (0:ℝ) 1 ×ˢ Ioo 0 θ
  let H (p:ℝ × ℝ) := p.1^(k+1)*(Real.sin p.2)^k
  have sub : U⊆V := prod_mono Ioo_subset_Ioi_self (fun u hu ↦ ⟨(by linarith [Real.pi_pos,hu.1] : -Real.pi<u),hu.2.trans_le tpi⟩)
  have int : IntegrableOn H U (volume.prod volume) :=
    ((show Continuous H by unfold H;fun_prop).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [←integral_indicator (planar_open _).measurableSet,←integral_comp_polarCoord_symm,polarCoord_target]
  have eq : (∫ z in V,z.1 • (P (Real.cos θ)).indicator (fun p:ℝ × ℝ ↦ p.2^k) (polarCoord.symm z))=
      ∫ z in V,U.indicator H z := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change p.1 • (P (Real.cos θ)).indicator (fun q:ℝ × ℝ=>q.2^k) (polarCoord.symm p) = U.indicator H p
    have conv : polarCoord.symm p ∈ P (Real.cos θ) ↔ p∈U := polar_mem hp.1 hp.2 tp tpi
    by_cases h:p∈U
    · rw [indicator_of_mem (conv.mpr h),indicator_of_mem h]
      change p.1*((p.1*Real.sin p.2)^k)=_
      unfold H; rw [mul_pow,pow_succ];ring
    · rw [indicator_of_notMem (fun v ↦ h (conv.mp v)),indicator_of_notMem h,smul_zero]
  rw [eq,setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),inter_eq_right.mpr sub]
  change (∫ z in Ioo (0:ℝ) 1 ×ˢ Ioo 0 θ,H z ∂volume.prod volume)=_
  rw [setIntegral_prod H int]
  unfold H
  simp_rw [integral_const_mul]
  rw [integral_mul_const,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (zero_le_one:0≤(1:ℝ)),_root_.integral_pow]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le tp.le]
  simp [Nat.cast_add,Nat.cast_one]
  left
  ring

theorem chord_angle {t:ℝ} (tp:0<t) (t2:t≤2) :
    let θ:=2*Real.arcsin (t/2)
    0<θ ∧ θ≤Real.pi ∧ Real.cos θ=1-t^2/2 := by
  have h₁ : -(1:ℝ)≤t/2 := by linarith
  have h₂ : t/2≤1 := by linarith
  have hp:=Real.arcsin_pos.mpr (show 0<t/2 by linarith)
  refine ⟨by positivity,by linarith [Real.arcsin_le_pi_div_two (t/2)],?_⟩
  rw [Real.cos_two_mul]
  have sum:=Real.sin_sq_add_cos_sq (Real.arcsin (t/2))
  rw [Real.sin_arcsin h₁ h₂] at sum
  nlinarith

theorem geometric_cap_formula {n:ℕ} (hn:2≤n) (x:sphere (0:E n) 1) {t:ℝ} (tp:0<t) (t2:t≤2) :
    (volume : Measure (E n)).toSphere.real (cap x t)=sphericalCapMeasure n t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have mp : 0<m+1 := by omega
  have h:=slice_volume (n:=m+1) x tp
  have real := congrArg ENNReal.toReal h
  change (volume : Measure (E (m+2))).toSphere.real (cap x t)=_ at real
  obtain ⟨ang,upper,co⟩:=chord_angle tp t2
  rw [ENNReal.toReal_mul] at real
  change _=(((m+1:ℕ):ℝ≥0∞)+1).toReal*(volume : Measure (ℝ × E (m+1))).real (region (1-t^2/2)) at real
  have dim : (((m+1:ℕ):ℝ≥0∞)+1).toReal=(m:ℝ)+2 := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_natCast, ENNReal.toReal_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [dim,volume_to_plane mp,←co,integral ang upper] at real
  unfold sphericalCapMeasure
  simp [Nat.cast_add,Nat.cast_one] at real ⊢
  convert real using 1
  field_simp <;> ring

end AngularIntegral
